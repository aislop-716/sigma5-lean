# /// script
# requires-python = ">=3.10"
# dependencies = ["numpy==2.2.6", "numba==0.65.0", "scipy==1.15.3", "zstandard==0.25.0"]
# ///
"""External check of the finite hypothesis of Sigma5.not_injective.

Download sigma5-data.zip from this repository's Releases. Do not extract it.
Use 64-bit Python and several GB of RAM and temporary space.

    python -m pip install numpy==2.2.6 numba==0.65.0 scipy==1.15.3 zstandard==0.25.0
    python -u verify.py sigma5-data.zip

The optional --out result.json records all bin bounds and the final ratio.
The implication from SparseInput to noninjectivity is checked in Sigma5.lean.
The computation and its correspondence to SparseInput are outside Lean.
"""
from pathlib import Path
from hashlib import sha256
from zipfile import ZipFile
from math import prod, isqrt
from time import perf_counter
import numpy as np
import numba as nb
import zstandard as zstd
import scipy
import sys
import argparse
import json
from tempfile import TemporaryDirectory
from fractions import Fraction as F

if not __debug__:
    raise RuntimeError("Assertions required")
nb.set_num_threads(min(nb.get_num_threads(),6))
P_COUNT=7490444
N=5384504
M=2448644
NFACT=120259660
BOUND=20_000_000_000_000
Q=65536
DIGEST='c29636b30d6927c9946d6852f35dd11b771549f10eaf8926d5fe52770c790a5d'
start=perf_counter()
def out(*args):
    print('%7.1f'%(perf_counter()-start),*args,flush=True)

@nb.njit(inline='always',boundscheck=True)
def varint(buf,t):
    s=0
    for shift in range(0,63,7):
        assert t<len(buf)
        b=int(buf[t])
        t+=1
        s|=(b&127)<<shift
        if b<128:
            return s,t
    raise ValueError("varint")

@nb.njit(boundscheck=True)
def decode(buf):
    ps=np.empty(P_COUNT,np.int64)
    gs=np.empty(P_COUNT,np.int32)
    st=np.empty(P_COUNT+1,np.int64)
    split=np.empty(P_COUNT,np.int64)
    labels=np.empty(NFACT,np.int64)
    p=1
    t=0
    pos=0
    for i in range(P_COUNT):
        gap,t=varint(buf,t)
        assert 0<gap<BOUND
        p+=2*gap
        assert p<=BOUND
        ps[i]=p
        code,t=varint(buf,t)
        assert 0<=code<2*N
        gs[i]=(code//2+1)*(1-2*(code%2))
        st[i]=pos
        n,t=varint(buf,t)
        assert 0<=n<192
        pos+=1  # omitted quartic factor, filled by Python exact quotient
        for _ in range(n):
            v,t=varint(buf,t)
            assert 0<=v<=BOUND//10
            labels[pos]=10*v+1 if v else 5
            pos+=1
        split[i]=pos
        w=p+1
        n,t=varint(buf,t)
        assert 0<=n<64
        for _ in range(n):
            v,t=varint(buf,t)
            assert 0<=v<=BOUND//2
            q=2*v+1 if v else 2
            assert w%q==0
            w//=q
            labels[pos]=q
            pos+=1
        assert 2<=w<=BOUND+1
        labels[pos]=w
        pos+=1
    st[P_COUNT]=pos
    assert pos==NFACT and t+1==len(buf) and buf[t]==0
    return ps,gs,st,split,labels

def extract(z,folder):
    raw=zstd.ZstdDecompressor().decompress(z.read('certificate.zst'),max_output_size=512*1024**2)
    ps,g,st,split,labels=decode(np.frombuffer(raw,dtype='u1'))
    del raw
    assert ps[0]>=3 and ps[-1]==19999999744493 and np.all(ps[1:]>ps[:-1])
    assert np.bincount(np.abs(g),minlength=N+1)[1:].min()>=1
    out('Decoded inputs and linear factors',len(ps),int(ps[-1]))
    for p,i,j in zip(ps,st,split):
        x=int(p)
        den=prod(labels[i+1:j].tolist())
        v,r=divmod((((x-1)*x+1)*x-1)*x+1,den)
        assert 2<=v<=BOUND and not r
        labels[i]=v
    assert labels.min()>=2 and labels.max()<=BOUND+1
    out('All products checked',len(labels))
    np.savez(folder/'inputs.npz',p=ps,g=g,st=st)
    np.save(folder/'labels.npy',labels)
    out('Input arrays saved')

def transcript(z,folder):
    raw=zstd.ZstdDecompressor().decompress(z.read('transcript.zst'),max_output_size=64*1024**2)
    a=np.fromstring(raw.decode('ascii'),dtype='i8',sep=' ')
    assert len(a)==N+M+2 and tuple(a[:2])==(N,M)
    H,D=a[2:2+N],a[2+N:]
    tb=np.array([int(x) for x in z.read('bent').split()],'i8')
    assert len(tb)==256 and 10000<=min(tb)<=max(tb)<=200000
    assert H.min()>=10000 and H.max()<=200000 and D.min()>=4096
    np.savez(folder/'transcript.npz',H=H,D=D,tb=tb)
    out('Read H and D',len(H),len(D),int(D.max()))

# For odd r, u = x/r modulo 2^64 is computed by unsigned wraparound.
# If u <= floor((2^64-1)/r), then ur and x coincide as ordinary integers.
@nb.njit(parallel=True)
def trial(x,inv,lim,end):
    hits=np.zeros(len(x),np.int32)
    for k in nb.prange(len(x)):
        p=x[k]
        u=0
        for i in range(end[k]):
            u+=int((p*inv[i])<=lim[i])
        hits[k]=u
    return hits

def prime_check(folder):
    p=np.load(folder/'inputs.npz')['p']
    qs=np.load(folder/'allq.npy')
    assert p.min()>=3 and np.all(p%2==1)
    assert qs[0]==2 and np.all(qs[1:]%2==1)
    sieve=np.ones(isqrt(BOUND+1)+1,bool)
    sieve[:2]=False
    for i in range(2,isqrt(len(sieve))+1):
        if sieve[i]:
            sieve[i*i::i]=False
    q=np.flatnonzero(sieve)[1:].astype('u8')
    inv=np.array([pow(int(v),-1,2**64) for v in q],'u8')
    lim=np.uint64(2**64-1)//q
    assert np.all(inv*q==1)
    tests=np.array([3,9,11,25,49,91,97,121,169,143,127*127],'u8')
    assert (trial(tests,inv,lim,np.searchsorted(q*q,tests,side='right'))>0).tolist()==[False,True,False,True,True,True,False,True,True,True,True]
    for x in (p,):
        # Interleave large and small numbers to balance work.
        x=x.astype('u8')
        ends=np.searchsorted(q*q,x,side='right')
        out('Trial divisions',len(x),int(ends.sum()))
        for i in range(6):
            h=trial(x[i::6].copy(),inv,lim,ends[i::6].copy())
            assert h.max()==0
            if len(x)==len(p):
                out('Input primes, batch',i+1,'of 6')
        out('Prime check passed',len(x))

def matrix(folder):
    # Each label contributes its signed multiplicity to the input bit.
    # All zero rows may be dropped by SparseInput.covered.
    import scipy.sparse as sp
    with np.load(folder/'inputs.npz') as inp:
        g,st=inp['g'],inp['st']
    arr=np.load(folder/'labels.npy')
    q,inv=np.unique(arr,return_inverse=True)
    assert len(q)==4554584
    np.save(folder/'allq.npy',q)
    out('Distinct labels',len(q))
    row=inv.ravel().astype('i4')
    assert np.array_equal(q[row],arr)
    del inv,arr
    c=np.repeat(g,np.diff(st))
    B=sp.coo_matrix((np.sign(c).astype('i4'),(row,np.abs(c)-1)),shape=(len(q),N)).tocsr()
    del row,c
    B.sum_duplicates()
    B.eliminate_zeros()
    B.sort_indices()
    assert B.nnz==94944014 and B.has_canonical_format
    assert np.max(np.abs(B.data))<1000
    norm=np.asarray(B.multiply(B).sum(axis=1,dtype=np.int64)).ravel()
    order=np.lexsort((-q,norm))
    order=order[norm[order]>0]
    assert len(order)==M
    B=B[order]
    assert B.has_canonical_format
    assert np.array_equal(np.diff(B.indptr)>0,np.ones(M,bool))
    out('Signed matrix',B.shape,B.nnz,'abs max',np.max(np.abs(B.data)),'norm max',norm.max())
    np.savez(folder/'matrix.npz',q=q[order],ptr=B.indptr,ind=B.indices,a=B.data,norm=norm[order])


def interval(seq):
    # Keep 128 most significant bits of an enclosure, in blocks of 256.
    lo=hi=1
    e=0
    for i in range(0,len(seq),256):
        z=prod(seq[i:i+256].tolist())
        lo*=z
        hi*=z
        drop=max(0,hi.bit_length()-128)
        lo>>=drop
        hi=-((-hi)>>drop)
        e+=drop
    return lo,hi,e

@nb.njit
def wnorm(ptr,ind,a,H):
    out=np.zeros(len(ptr)-1,np.int64)
    for j in range(len(out)):
        s=0
        for k in range(ptr[j],ptr[j+1]):
            s+=a[k]*a[k]*H[ind[k]]
        out[j]=s
    return out

# The cumulative multipliers of each row divided by Q give the
# existential vector v in SparseInput.col or SparseInput.row.
# Row corrections use only strict predecessors. Nearest-integer updates
# never increase the relevant squared norm. Corrected rows start with
# squared norm <= 10^6. The weight ratio is <= 20, so |r_i| < 2^29
# and weighted dot products are below 2^54 in absolute value.
# Divisors for outward rounding: Q^2/256 = 2^24 for columns,
# Q^2 * 65536/4096 = 2^36 for rows. Row sums are split at 16 bits.
@nb.njit(nogil=True)
def project(first,last,rowmode,ptr,ind,a,den,norm,weights,q,cp,ri,
            r,hit,seen,touch,rows,results):
    for target in range(first,last):
        if rowmode:
            size=ptr[target+1]-ptr[target]
            if size>=128 or q[target]==2 or norm[target]>10**6:
                results[target]=max(4096,(den[target]+15)//16)
                continue
            stop=target
            passes=5
            expand=size<=48
            K=40
            nt=0
            for k in range(ptr[target],ptr[target+1]):
                v=ind[k]
                touch[nt]=v
                nt+=1
                hit[v]=True
                r[v]=a[k]*Q
        else:
            stop=M
            passes=6
            expand=True
            K=80
            nt=1
            touch[0]=target
            hit[target]=True
            r[target]=Q
        nr=0
        for i in range(nt):
            v=touch[i]
            for k in range(cp[v],cp[v+1]):
                h=ri[k]
                if h>=stop: break
                if not seen[h]:
                    rows[nr]=h
                    nr+=1
                    seen[h]=True
        for turn in range(passes):
            for j in range(nr):
                h=rows[j]
                lo=ptr[h]
                hi=ptr[h+1]
                dot=0
                if rowmode:
                    for k in range(lo,hi):
                        v=ind[k]
                        dot+=r[v]*a[k]*weights[v]
                else:
                    for k in range(lo,hi):
                        dot+=r[ind[k]]*a[k]
                d=den[h]
                if 2*abs(dot)<d:
                    continue
                z=(abs(dot)+d//2)//d
                if dot<0:
                    z=-z
                for k in range(lo,hi):
                    v=ind[k]
                    if not hit[v]:
                        touch[nt]=v
                        nt+=1
                        hit[v]=True
                    r[v]-=z*a[k]
            if turn+1==passes: break
            for j in range(nr//2):
                rows[j],rows[nr-1-j]=rows[nr-1-j],rows[j]
            if expand and turn%2==0:
                for i in range(nt):
                    v=touch[i]
                    t=min(abs(r[v])*K,1000*Q)
                    cap=(t*t)>>32
                    if cap<3: continue # verified minimum norm
                    for k in range(cp[v],cp[v+1]):
                        h=ri[k]
                        if h>=stop or norm[h]>cap: break
                        if not seen[h]:
                            rows[nr]=h
                            nr+=1
                            seen[h]=True
        s=0
        low=0
        for i in range(nt):
            v=touch[i]
            b=r[v]*r[v]
            if rowmode:
                s+=(b>>16)*weights[v]
                low+=(b&65535)*weights[v]
            else:
                s+=b
            r[v]=0
            hit[v]=False
        for j in range(nr):
            seen[rows[j]]=False
        if rowmode:
            # s*2^16 + low is the exact weighted squared residual.
            score=(s+((low+65535)>>16)+(1<<20)-1)>>20
            assert score<=((den[target]+15)>>4)
            results[target]=max(4096,score)
        else:
            assert s<=Q*Q
            results[target]=max(1,(s+(1<<24)-1)>>24)

def projection(folder):
    from concurrent.futures import ThreadPoolExecutor
    from threading import local
    from scipy.sparse import csr_matrix
    with np.load(folder/'matrix.npz') as mat:
        q,ptr,ind,a,norm=[mat[k] for k in ('q','ptr','ind','a','norm')]
    assert len(q)==M
    assert norm.min()>=3 and norm.max()==34693187
    assert abs(a.min())<=24 and a.max()<=24
    with np.load(folder/'transcript.npz') as tr:
        H,D,tb=tr['H'],tr['D'],tr['tb']
    B=csr_matrix((a,ind,ptr),shape=(M,N))
    assert B.has_canonical_format
    short=np.flatnonzero((np.diff(ptr)<=40)&(norm<=1000000)).astype('i4')
    T=B[short].T.tocsr()
    T.sort_indices()
    assert T.has_canonical_format
    cp=T.indptr
    ri=short[T.indices]
    assert len(ri)==19033448
    del B,T,short
    nw=wnorm(ptr,ind,a,H)
    out('Short row references',len(ri),'minimum norm',int(norm.min()))
    tls=local()
    def init():
        tls.arrays=(np.zeros(N,'i8'),np.zeros(N,'?'),np.zeros(M,'?'),np.empty(N,'i4'),np.empty(M,'i4'))
    for rowmode in (False,True):
        den=nw if rowmode else norm
        count=M if rowmode else N
        results=np.zeros(count,'i8')
        inputs=(rowmode,ptr,ind,a,den,norm,H,q,cp,ri)
        def block(start):
            stop=min(start+4096,count)
            project(start,stop,*inputs,*tls.arrays,results)
            expected=D[start:stop] if rowmode else H[start:stop]
            actual=results[start:stop] if rowmode else tb[results[start:stop]-1]
            if not np.array_equal(expected,actual):
                i=np.flatnonzero(expected!=actual)[0]
                raise ValueError((rowmode,start+i,expected[i],actual[i]))
            return stop
        init()
        block(0)
        name='rows' if rowmode else 'columns'
        out('Checking',name,count)
        with ThreadPoolExecutor(max_workers=nb.get_num_threads(),initializer=init) as pool:
            for stop in pool.map(block,range(4096,count,4096)):
                if stop%524288==0 or stop==count:
                    out(name,stop,'matched')
        assert np.all(results>=1)
        if not rowmode:
            assert results.max()<=256
            np.save(folder/'bins.npy',results)
    out('All projection entries reproduced')


def verify_sparse(archive,folder):
    if digest(archive)!=DIGEST:
        raise ValueError("Wrong ZIP digest")
    folder.mkdir(exist_ok=False,parents=True)
    with ZipFile(archive) as z:
        transcript(z,folder)
        extract(z,folder)
    matrix(folder)
    prime_check(folder)
    projection(folder)
    out("Sparse checks completed")


GRID = 1 << 18
S = 10**36
STRIDE = GRID // 2048
A = F(69, 100)


def pi_bounds():
    # atan(1/2)+atan(1/3) = pi/4. Alternating series through index 79.
    lo = sum(F(4*(-1)**j, (2*j+1)*q**(2*j+1)) for q in (2,3) for j in range(80))
    hi = lo + sum(F(4, 161*q**161) for q in (2,3))
    return F(int(S*lo), S), F(int(S*hi)+1, S)


def sqrt_hi(x):
    u = F(isqrt(int(x*S*S))+1, S)
    assert u*u >= x > 0
    return u


def exp_lo(x):
    # Positive Taylor polynomial.
    assert 0 <= x <= 1
    y = F(1)
    for k in range(24, 0, -1):
        y = 1 + y*x/k
    return y


def prefix():
    # e_k / S <= exp(-k^2/(2*GRID^2)). The ratio for step k is
    # exp(-(2k-1)/(2*GRID^2)); use exp(-x) >= 1-x and round down.
    e = S
    factor = S - (S+2*GRID*GRID-1)//(2*GRID*GRID)
    delta = S - (S+GRID*GRID-1)//(GRID*GRID)
    mass = moment = 0
    out = [(0, S, 0, 0)]
    for k in range(1, 8*GRID+1):
        e = e*factor//S
        factor = factor*delta//S
        mass += e
        if k <= 4*GRID:
            moment += (k-1)**2*e
            if k % STRIDE == 0:
                out.append((k, e, mass, moment))
    assert 0 < e <= S
    return out, mass


def scalar_table(limits):
    # For bin j, V = a^2 L, c = 1/(2V), r = k^2/(2 GRID^2).
    # Use disjoint cells on both sides, each of width sqrt(V)/GRID.
    # Let e_i/S bound exp(-i^2/(2 GRID^2)) from below.
    # MassCert: height exp(r)*e_i/S - 1 up to k. After multiplication
    # by exp(-r), mass_ok suffices for MassCert.total.
    # CostCert: height min((i-1)^2,k^2)*e_i/(2 GRID^2 S sqrt(V) root)
    # up to 8 GRID. Both halves sum to capped. Since cV = 1/2,
    # loss = 1/2 - capped. Taking logs of the weight bound gives Bins.scalar.
    assert len(limits)==256 and min(limits)>0
    pi_lo, pi_hi = pi_bounds()
    root = sqrt_hi(2*pi_hi)
    sums, full = prefix()
    rows = []
    for j, limit in enumerate(limits, 1):
        L = F(j, 256)
        V = A*A*L
        width = sqrt_hi(V)
        def mass_ok(i):
            k, e, area, _ = sums[i]
            rem = root - F(2*area, GRID*S)
            room = 2 - 2*width*k/GRID
            return rem>0 and room>0 and width*rem < room*e/S
        lo,hi = 0,len(sums)
        while lo+1<hi:
            i = (lo+hi)//2
            if mass_ok(i):
                lo=i
            else:
                hi=i
        assert mass_ok(lo)
        k,e,area,moment = sums[lo]
        # Lower sum of min(c t^2,r) times Gaussian density on the two sides.
        capped = F(moment+k*k*(full-area), GRID**3*S)/root
        loss = F(1,2)-capped
        x = 1 - 2*loss/L
        rhs = 65536*(A*A/4)*(2*pi_lo)*exp_lo(x)
        u = min(limit,int(rhs))
        assert 0 < u <= rhs
        rows.append(dict(j=j, cut=k, upper=u, original=limit,
                         loss_num=loss.numerator,loss_den=loss.denominator))
    return rows


def digest(path):
    with path.open("rb") as f:
        h=sha256()
        for chunk in iter(lambda:f.read(1024*1024), b''):
            h.update(chunk)
        return h.hexdigest()


def finish(archive, work, rows):
    n,m=N,M
    with np.load(work/"transcript.npz", allow_pickle=False) as t:
        H,D,table=t["H"],t["D"],t["tb"]
    bins=np.load(work/"bins.npy",allow_pickle=False)
    assert bins.shape==(n,) and 1<=bins.min() and bins.max()<=256
    assert np.array_equal(table[bins-1],H)
    weights=np.array([row["upper"] for row in rows],dtype=np.int64)
    assert len(weights)==256 and np.all(weights>0)
    W=weights[bins-1]
    assert np.all(W<=H) and np.all(D>=4096)
    a,_,k=interval(W)
    _,d,e=interval(D)
    shift=k+2*(n-m)+12*m-16*n-e
    assert a>0 and d>0
    bits=shift+a.bit_length()-d.bit_length()
    while (a<<max(0,shift-bits)) <= (d<<max(0,bits-shift)):
        bits-=1
    if bits<0:
        raise ValueError("Insufficient determinant margin")
    assert (a<<max(0,shift)) > (d<<max(0,-shift))
    assert digest(archive)==DIGEST
    out("Integer comparison: ratio strictly greater than 2^"+str(bits))
    return {
        "status":"PASS_EXTERNAL",
        "claim":"Nonempty (Sigma5.SparseInput 5384504 7490444 4554584 2448644 256)",
        "archive_sha256":DIGEST,
        "checker_sha256":digest(Path(__file__)),
        "runtime":{"python":sys.version.split()[0], "numpy":np.__version__,
                   "numba":nb.__version__, "scipy":scipy.__version__, "zstandard":zstd.__version__},
        "n":n,"m":m,"p":P_COUNT,"q":4554584,
        "nnz":94944014,"factors":NFACT,
        "column_bins_le_i64_sha256":sha256(bins.astype("<i8",copy=False).tobytes()).hexdigest(),
        "histogram":np.bincount(bins,minlength=257)[1:].tolist(),
        "W_le_i64_sha256":sha256(W.astype("<i8",copy=False).tobytes()).hexdigest(),
        "ratio_bound":{"numerator":a,"denominator":d,"shift":shift,"strict_exponent":bits},
        "scalar_grid":{"N":GRID, "S":S, "a":str(A)},
        "bins":rows
    }


def scalar_checks(archive):
    if digest(archive)!=DIGEST:
        raise ValueError("Archive SHA-256 mismatch")
    with ZipFile(archive) as z:
        limits=list(map(int,z.read("w345").split()))
        old=list(map(int,z.read("bent").split()))
    rows=scalar_table(limits)
    assert len(rows)==len(old)==256
    assert all(0<row['upper']<=h for row,h in zip(rows,old))
    out("256 bins checked by rational lower sums")
    return rows


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path, nargs='?', default=Path('sigma5-data.zip'))
    parser.add_argument('--tmp',type=Path, help="existing parent for temporary files")
    parser.add_argument('--out',type=Path,help='optional fresh path for a JSON report')
    a=parser.parse_args()
    if a.out and a.out.exists():
        parser.error("Choose a new --out path")
    rows=scalar_checks(a.archive)
    with TemporaryDirectory(dir=a.tmp,prefix='sigma5-') as t:
        work=Path(t)/'tables'
        verify_sparse(a.archive,work)
        result=finish(a.archive,work,rows)
    if a.out:
        with a.out.open('x',encoding='utf8') as f:
            json.dump(result,f,indent=2,ensure_ascii=False)
            f.write("\n")
    out(result['status'], result['claim'])

if __name__=="__main__":
    main()
