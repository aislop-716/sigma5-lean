import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Star
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Order.CompletePartialOrder
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sufficient condition for noninjectivity of the divisor fifth-power sum

The theorem is conditional on the existence of finite data satisfying
the inequalities in Sigma5.SparseInput. The computation is separate.
-/

section Rows

/-!
# Extracting independent rows from an ordered residual certificate

Apply Gram–Schmidt to the rows scaled by the square roots of the weights.
Keep exactly those indices for which the orthogonal vector is nonzero.
The coefficients on these indices form a unit lower triangular matrix,
so the selected Gram determinant is the product of the squared residual
norms. Each norm is bounded by any residual using only previous rows.
-/

open Matrix InnerProductSpace
open scoped RealInnerProductSpace

namespace Sigma5
namespace Rows

variable {m n r : ℕ}

private theorem gs_residual (f : Fin m → EuclideanSpace ℝ (Fin n))
    (i : Fin m) (v : Fin m → ℝ) (hv : ∀ j, i ≤ j → v j = 0) :
    ‖gramSchmidt ℝ f i‖ ^ 2 ≤ ‖f i - ∑ j, v j • f j‖ ^ 2 := by
  let g := gramSchmidt ℝ f
  have hor : ⟪g i, f i⟫ = ‖g i‖ ^ 2 := by
    rw [gramSchmidt_def'' ℝ f i, inner_add_right, inner_sum]
    rw [Finset.sum_eq_zero, add_zero]
    · exact real_inner_self_eq_norm_sq _
    intro j hj
    rw [inner_smul_right, gramSchmidt_orthogonal ℝ f (Finset.mem_Iio.mp hj).ne', mul_zero]
  have he : ⟪g i, f i - ∑ j, v j • f j⟫ = ‖g i‖ ^ 2 := by
    rw [inner_sub_right, hor, inner_sum, Finset.sum_eq_zero, sub_zero]
    intro j _
    rw [inner_smul_right]
    rcases lt_or_ge j i with h | h
    · rw [gramSchmidt_inv_triangular ℝ f h, mul_zero]
    · rw [hv j h, zero_mul]
  have hn := sq_nonneg ‖g i - (f i - ∑ j, v j • f j)‖
  rw [norm_sub_sq_real, he] at hn
  change ‖g i‖ ^ 2 ≤ _
  linarith only [hn]

private noncomputable def weighted (X : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ)
    (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun k => X i k * Real.sqrt (w k))

private theorem weighted_bound (X : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ)
    (hw : ∀ k, 0 < w k) (i : Fin m) (v : Fin m → ℝ) (hv : ∀ j, i ≤ j → v j = 0) :
    ‖gramSchmidt ℝ (weighted X w) i‖ ^ 2 ≤
      ∑ k, w k * (X i k - ∑ j, v j * X j k)^2 := by
  apply (gs_residual (weighted X w) i v hv).trans_eq
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [PiLp.sub_apply, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply,
    weighted, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  simp_rw [← mul_assoc (v _) (X _ k), ← Finset.sum_mul, ← sub_mul, mul_pow,
    Real.sq_sqrt (hw k).le, mul_comm _ (w k)]

private noncomputable def coeff (f : Fin m → EuclideanSpace ℝ (Fin n))
    (i j : Fin m) : ℝ :=
  (if j = i then 1 else 0) + if j < i then
    ⟪gramSchmidt ℝ f j, f i⟫ / ‖gramSchmidt ℝ f j‖ ^ 2 else 0

private theorem expand (f : Fin m → EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    f i = ∑ j, coeff f i j • gramSchmidt ℝ f j := by
  simp only [coeff, add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [← Finset.sum_filter]
  have h : Finset.univ.filter (fun j => j < i) = Finset.Iio i := by ext; simp
  rw [h]
  simpa only [RCLike.ofReal_real_eq_id, id_eq] using gramSchmidt_def'' ℝ f i

private theorem factor (X : Matrix (Fin m) (Fin n) ℝ) (w : Fin n → ℝ)
    (e : Fin r ↪o Fin m)
    (hs : ∀ i, i ∉ Set.range e → gramSchmidt ℝ (weighted X w) i = 0) :
    X * diagonal (fun k => Real.sqrt (w k)) =
      (Matrix.of fun i j => coeff (weighted X w) i (e j)) *
      (Matrix.of fun j k => gramSchmidt ℝ (weighted X w) (e j) k) := by
  let f := weighted X w
  have hex (i : Fin m) : f i = ∑ j, coeff f i (e j) • gramSchmidt ℝ f (e j) := by
    refine (expand f i).trans (Fintype.sum_of_injective e e.injective _ _ ?_ (fun _ => rfl)).symm
    intro j hj
    change coeff f i j • gramSchmidt ℝ (weighted X w) j = 0
    rw [hs j hj, smul_zero]
  ext i k
  rw [mul_diagonal, Matrix.mul_apply]
  have h := congrArg (fun u : EuclideanSpace ℝ (Fin n) => u k) (hex i)
  simpa only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
    of_apply, f, weighted, WithLp.ofLp_toLp] using h

private theorem coeff_det (f : Fin m → EuclideanSpace ℝ (Fin n)) (e : Fin r ↪o Fin m) :
    (Matrix.of fun i j => coeff f (e i) (e j)).det = 1 := by
  rw [Matrix.det_of_isLowerTriangular]
  · simp [coeff]
  intro i j hij
  have h : i < j := hij
  simp [coeff, h.ne', h.not_gt]

private theorem orthogonal_gram (f : Fin m → EuclideanSpace ℝ (Fin n)) (e : Fin r ↪o Fin m) :
    let G := Matrix.of fun j k => gramSchmidt ℝ f (e j) k
    G * Gᵀ = diagonal fun i => ‖gramSchmidt ℝ f (e i)‖ ^ 2 := by
  intro G
  ext i j
  have h : (G * Gᵀ) i j = ⟪gramSchmidt ℝ f (e j), gramSchmidt ℝ f (e i)⟫ := by
    simp [G, Matrix.mul_apply, EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
  rw [h]
  by_cases hij : i = j
  · subst j
    rw [diagonal_apply_eq, real_inner_self_eq_norm_sq]
  · rw [diagonal_apply_ne _ hij, gramSchmidt_orthogonal ℝ f (e.injective.ne (Ne.symm hij))]

private theorem positive (E : Matrix (Fin r) (Fin n) ℝ) (w : Fin n → ℝ)
    (h : 0 < (E * diagonal w * Eᵀ).det) :
    0 < (E * Eᵀ).det := by
  have hu := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h.ne')
  have hinj : Function.Injective (fun x => x ᵥ* E) := by
    intro x y hxy
    apply Matrix.vecMul_injective_iff_isUnit.mpr hu
    change x ᵥ* E = y ᵥ* E at hxy
    simp only [← vecMul_vecMul, hxy]
  have hp := Matrix.PosDef.mul_mul_conjTranspose_same .one hinj
  rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial] at hp
  exact hp.det_pos

private theorem gram_det (E G : Matrix (Fin r) (Fin n) ℝ)
    (L : Matrix (Fin r) (Fin r) ℝ) (w : Fin n → ℝ) (hw : ∀ k, 0 < w k)
    (hL : L.det = 1) (hE : E * diagonal (fun k => Real.sqrt (w k)) = L * G) :
    (E * diagonal w * Eᵀ).det = (G * Gᵀ).det := by
  let S := diagonal (fun k => Real.sqrt (w k))
  have hs : S * Sᵀ = diagonal w := by
    unfold S
    rw [diagonal_transpose, diagonal_mul_diagonal]
    exact congrArg diagonal (funext fun i => Real.mul_self_sqrt (hw i).le)
  change E * S = L * G at hE
  calc
    _ = (E * S * (E * S)ᵀ).det := by
      rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc E S, hs]
    _ = (L * (G * Gᵀ) * Lᵀ).det := by
      rw [hE, transpose_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    _ = _ := by rw [det_mul, det_mul, det_transpose, hL, one_mul, mul_one]

private theorem span (X : Matrix (Fin m) (Fin n) ℝ)
    (E G : Matrix (Fin r) (Fin n) ℝ) (L : Matrix (Fin r) (Fin r) ℝ)
    (C : Matrix (Fin m) (Fin r) ℝ) (w : Fin n → ℝ) (hw : ∀ k, 0 < w k)
    (hL : L.det = 1) (hE : E * diagonal (fun k => Real.sqrt (w k)) = L * G)
    (hX : X * diagonal (fun k => Real.sqrt (w k)) = C * G) :
    ∃ F : Matrix (Fin m) (Fin r) ℝ, X = F * E := by
  refine ⟨C * L⁻¹, ?_⟩
  have hu : IsUnit L.det := hL.symm ▸ isUnit_one
  have hh : X * diagonal (fun k => Real.sqrt (w k)) =
      C * L⁻¹ * E * diagonal (fun k => Real.sqrt (w k)) := by
    rw [hX, Matrix.mul_assoc _ E, hE, Matrix.mul_assoc C, ← Matrix.mul_assoc L⁻¹,
      Matrix.nonsing_inv_mul L hu, Matrix.one_mul]
  ext i k
  apply mul_right_cancel₀ (Real.sqrt_pos.mpr (hw k)).ne'
  simpa only [mul_diagonal] using congrArg (fun A => A i k) hh

end Rows

open Rows

/-- A residual bound certified in the original row order also bounds the weighted
Gram determinant of a full independent subset of the original integral rows. -/
theorem extract_rows {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ)
    (w : Fin n → ℝ) (d : Fin m → ℝ) (hw : ∀ k, 0 < w k) (hd : ∀ i, 1 ≤ d i)
    (hres : ∀ i, ∃ v : Fin m → ℝ, (∀ j, i ≤ j → v j = 0) ∧
      (∑ k, w k * ((B i k : ℝ) - ∑ j, v j * (B j k : ℝ))^2) ≤ d i) :
    ∃ r ≤ m, ∃ E : Matrix (Fin r) (Fin n) ℤ,
      0 < ((E.map Int.cast : Matrix (Fin r) (Fin n) ℝ) * (E.map Int.cast)ᵀ).det ∧
      (∃ C : Matrix (Fin m) (Fin r) ℝ, B.map Int.cast = C * E.map Int.cast) ∧
      (E.map Int.cast * diagonal w * (E.map Int.cast)ᵀ).det ≤ ∏ i, d i := by
  classical
  let X : Matrix (Fin m) (Fin n) ℝ := B.map Int.cast
  let f := weighted X w
  let g := gramSchmidt ℝ f
  let s := Finset.univ.filter fun i => g i ≠ 0
  let r := s.card
  let e : Fin r ↪o Fin m := s.orderEmbOfFin rfl
  have hr : r ≤ m := by simpa using Finset.card_le_univ s
  have hs : ∀ i, i ∉ Set.range e → g i = 0 := by
    simp [e, Finset.range_orderEmbOfFin, s]
  have hn (i : Fin r) : g (e i) ≠ 0 := (Finset.mem_filter.mp
    (s.orderEmbOfFin_mem rfl i)).2
  let E := B.submatrix e id
  let Y : Matrix (Fin r) (Fin n) ℝ := E.map Int.cast
  let G := Matrix.of fun (j : Fin r) (k : Fin n) => g (e j) k
  let L := Matrix.of fun i j => coeff f (e i) (e j)
  let C := Matrix.of fun i j => coeff f i (e j)
  have hL : L.det = 1 := coeff_det f e
  have hX : X * diagonal (fun k => Real.sqrt (w k)) = C * G := factor X w e hs
  have hY : Y * diagonal (fun k => Real.sqrt (w k)) = L * G := by
    ext i k
    have h := congrArg (fun A => A (e i) k) hX
    rw [mul_diagonal, Matrix.mul_apply] at h ⊢
    exact h
  have hdet : (Y * diagonal w * Yᵀ).det = ∏ i, ‖g (e i)‖ ^ 2 := by
    rw [gram_det Y G L w hw hL hY]
    have ho : G * Gᵀ = diagonal (fun i => ‖g (e i)‖ ^ 2) := orthogonal_gram f e
    rw [ho, det_diagonal]
  have hpos : 0 < (Y * diagonal w * Yᵀ).det := by
    rw [hdet]
    exact Finset.prod_pos fun i _ => pow_pos (norm_pos_iff.mpr (hn i)) _
  refine ⟨r, hr, E, positive Y w hpos, span X Y G L C w hw hL hY hX, hdet.trans_le ?_⟩
  refine Finset.prod_le_prod_of_injOn₀ e e.injective.injOn (Finset.subset_univ _)
    ?_ (fun _ _ => sq_nonneg _) (fun i _ _ => hd i)
  intro i _
  obtain ⟨v, hv, h⟩ := hres (e i)
  exact (weighted_bound X w hw (e i) v hv).trans h

end Sigma5

end Rows

section Arithmetic

/-!
# From a signed integer kernel relation to a collision for the divisor fifth-power sum

Each base is prime, and the list of bases has no repetitions. The output labels
need not be primes or even be distinct. The argument uses only the certified
product identity for each base. A positive or negative entry of the signed
group vector allocates the base to one of two disjoint products.
-/

namespace Sigma5

open Finset

/-- A finite signed factor table. The matrix consists of signed sums of the
multiplicities of each label over the inputs controlled by one coordinate. -/
structure Data (n p q : ℕ) where
  prime : Fin p → ℕ
  isPrime : ∀ i, (prime i).Prime
  distinct : Function.Injective prime
  group : Fin p → Fin n
  covers : Function.Surjective group
  neg : Fin p → Bool
  base : Fin q → ℕ
  a : Fin q → Fin p → ℕ
  factors : ∀ i, prime i ^ 5 + 1 = ∏ j, base j ^ a j i
  B : Fin q → Fin n → ℤ
  entries : ∀ j k, B j k = ∑ i, if group i = k then
    (if neg i then -(a j i : ℤ) else (a j i : ℤ)) else 0

variable {n p q : ℕ}

namespace Data
variable (D : Data n p q)

/-- Sign of the base's contribution after cancelling common factors. -/
def side (z : Fin n → ℤ) (i : Fin p) : ℤ :=
  if D.neg i then -z (D.group i) else z (D.group i)

/-- The bases assigned to a specified side of the relation. -/
def part (z : Fin n → ℤ) (s : ℤ) : Finset (Fin p) :=
  univ.filter (fun i => D.side z i = s)

theorem apply_row (z : Fin n → ℤ) (j : Fin q) :
    ∑ k, D.B j k * z k = ∑ i, (D.a j i : ℤ) * D.side z i := by
  simp_rw [D.entries, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single_of_mem (D.group i) (mem_univ _) (fun k _ h => ?_)]
  · simp [side, ite_mul, mul_ite]
  · simp [Ne.symm h]

theorem side_trichotomy {z : Fin n → ℤ} (hsmall : ∀ i, |z i| ≤ 1) (i : Fin p) :
    D.side z i = -1 ∨ D.side z i = 0 ∨ D.side z i = 1 := by
  have h := abs_le.mp (hsmall (D.group i))
  unfold side
  split <;> omega

/-- An integer kernel vector of sup norm at most one equates the total
multiplicities of each label on the two sides. -/
theorem exponents_eq (z : Fin n → ℤ) (hsmall : ∀ i, |z i| ≤ 1)
    (hker : ∀ j, ∑ i, D.B j i * z i = 0) (j : Fin q) :
    ∑ i ∈ D.part z 1, D.a j i = ∑ i ∈ D.part z (-1), D.a j i := by
  apply Int.ofNat_inj.mp
  rw [← sub_eq_zero, ← hker j, D.apply_row]
  unfold part
  rw [sum_filter, sum_filter, Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rcases D.side_trichotomy hsmall i with h | h | h <;> simp [h]

theorem parts_ne (z : Fin n → ℤ) (hz : z ≠ 0) (hsmall : ∀ i, |z i| ≤ 1) :
    D.part z 1 ≠ D.part z (-1) := by
  intro heq
  apply hz
  funext k
  obtain ⟨i, rfl⟩ := D.covers k
  have h : i ∈ D.part z 1 ↔ i ∈ D.part z (-1) := by rw [heq]
  simp only [part, mem_filter, mem_univ, true_and] at h
  have ht := D.side_trichotomy hsmall i
  have h0 : D.side z i = 0 := by omega
  cases hi : D.neg i <;> simpa [side, hi] using h0

/-- Multiply the bases on one side. -/
def input (s : Finset (Fin p)) : {x : ℕ // 0 < x} :=
  ⟨∏ i ∈ s, D.prime i, prod_pos fun i _ => (D.isPrime i).pos⟩

theorem mem_iff_dvd (s : Finset (Fin p)) (i : Fin p) :
    i ∈ s ↔ D.prime i ∣ (D.input s).val := by
  change i ∈ s ↔ D.prime i ∣ ∏ k ∈ s, D.prime k
  constructor
  · exact fun hi => dvd_prod_of_mem _ hi
  · intro hi
    obtain ⟨k, hk, hd⟩ := ((D.isPrime i).prime.dvd_finsetProd_iff D.prime).mp hi
    have h := D.distinct ((Nat.prime_dvd_prime_iff_eq (D.isPrime i) (D.isPrime k)).mp hd)
    exact h.symm ▸ hk

theorem input_injective : Function.Injective D.input := by
  intro s t h
  ext i
  rw [D.mem_iff_dvd s, D.mem_iff_dvd t, h]

theorem sigma_input (s : Finset (Fin p)) :
    ∑ d ∈ (D.input s).val.divisors, d ^ 5 = ∏ j, D.base j ^ (∑ i ∈ s, D.a j i) := by
  change ArithmeticFunction.sigma 5 (∏ i ∈ s, D.prime i) = _
  rw [ArithmeticFunction.isMultiplicative_sigma.map_prod D.prime]
  · have single (i : Fin p) :
        ArithmeticFunction.sigma 5 (D.prime i) = ∏ j, D.base j ^ D.a j i := by
      rw [← D.factors]
      simpa [sum_range_succ, Nat.add_comm] using
        (ArithmeticFunction.sigma_apply_prime_pow (k := 5) (i := 1) (D.isPrime i))
    simp_rw [single]
    rw [prod_comm]
    exact prod_congr rfl (fun j _ => (Finset.prod_pow_eq_pow_sum s (D.a j) (D.base j)))
  · exact fun i _ k _ hik =>
      (Nat.coprime_primes (D.isPrime i) (D.isPrime k)).mpr (D.distinct.ne hik)

end Data

/-- The arithmetic conclusion uses no estimates once a nonzero short integer
kernel vector is available. -/
theorem not_injective_of_kernel (D : Data n p q) (z : Fin n → ℤ) (hz : z ≠ 0)
    (hsmall : ∀ i, |z i| ≤ 1) (hker : ∀ j, ∑ i, D.B j i * z i = 0) :
    ¬ Function.Injective (fun x : {x : ℕ // 0 < x} => ∑ d ∈ x.val.divisors, d ^ 5) := by
  intro hinj
  apply D.parts_ne z hz hsmall
  apply D.input_injective
  apply hinj
  dsimp only
  rw [D.sigma_input, D.sigma_input]
  simp_rw [D.exponents_eq z hsmall hker]

end Sigma5

end Arithmetic

section Lattice

/-!
Blichfeldt's principle in lattice coordinates, followed by the conversion of a
difference in an open section into a nonzero ternary kernel vector.
-/

open MeasureTheory
open scoped Pointwise

namespace Sigma5

private theorem section_difference {s : ℕ} (S : Set (Fin s → ℝ))
    (hS : MeasurableSet S) (hvol : 1 < volume S) :
    ∃ z : Fin s → ℤ, z ≠ 0 ∧ ∃ x ∈ S, ∃ y ∈ S, ∀ k, (z k : ℝ) = x k - y k := by
  let b := Pi.basisFun ℝ (Fin s)
  have hv : volume (ZSpan.fundamentalDomain b) < volume S := by
    rw [show b = Pi.basisFun ℝ (Fin s) from rfl, ZSpan.fundamentalDomain_pi_basisFun,
        volume_pi, Measure.pi_pi, Real.volume_Ico, sub_zero, ENNReal.ofReal_one,
        Finset.prod_const_one]
    exact hvol
  have fund := ZSpan.isAddFundamentalDomain' b volume
  have : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    change Countable (Submodule.span ℤ (Set.range b))
    infer_instance
  obtain ⟨u, v, huv, h⟩ := exists_pair_mem_lattice_not_disjoint_vadd
    fund hS.nullMeasurableSet hv
  obtain ⟨_, ⟨y, hy, rfl⟩, x, hx, he⟩ := Set.not_disjoint_iff.mp h
  have hm : (u.val - v.val) ∈ Submodule.span ℤ (Set.range b) :=
    Submodule.sub_mem _ u.property v.property
  have hz : ∀ k : Fin s, ∃ a : ℤ, (a : ℝ) = u.val k - v.val k := by
    intro k
    obtain ⟨a, ha⟩ := (b.mem_span_iff_repr_mem ℤ _).mp hm k
    exact ⟨a, by simpa [b] using ha⟩
  choose z hz using hz
  refine ⟨z, ?_, x, hx, y, hy, ?_⟩
  · intro hzero
    apply huv
    apply Subtype.ext
    funext k
    have hk := hz k
    rw [hzero] at hk
    exact sub_eq_zero.mp (by simpa using hk.symm)
  · intro k
    rw [hz]
    change v.val + x = u.val + y at he
    have hk := congrFun he k
    simp only [Pi.add_apply] at hk
    linarith

theorem ternary_of_volume {m n s : ℕ} (B : Fin m → Fin n → ℤ) (U : Fin n → Fin s → ℤ)
    (hind : ∀ z : Fin s → ℤ, (∀ i, ∑ k, U i k * z k = 0) → z = 0)
    (hker : ∀ j k, ∑ i, B j i * U i k = 0)
    (hvol : 1 < volume {x : Fin s → ℝ | ∀ i, |∑ k, (U i k : ℝ) * x k| < 1}) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ (∀ i, |z i| ≤ 1) ∧ ∀ j, ∑ i, B j i * z i = 0 := by
  let S := {x : Fin s → ℝ | ∀ i, |∑ k, (U i k : ℝ) * x k| < 1}
  have hS : MeasurableSet S := by
    unfold S
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro i
    exact measurableSet_lt (by fun_prop) measurable_const
  obtain ⟨z, hz, x, hx, y, hy, hxy⟩ := section_difference S hS hvol
  refine ⟨fun i => ∑ k, U i k * z k, ?_, ?_, ?_⟩
  · intro hzero
    exact hz (hind z (fun i => congrFun hzero i))
  · intro i
    have hlt : |((∑ k, U i k * z k : ℤ) : ℝ)| < 2 := by
      push_cast
      simp_rw [hxy, mul_sub, Finset.sum_sub_distrib]
      have h1 := abs_lt.mp (hx i)
      have h2 := abs_lt.mp (hy i)
      apply abs_lt.mpr
      constructor <;> linarith
    have hlt' : |∑ k, U i k * z k| < 2 := by exact_mod_cast hlt
    exact Int.le_of_lt_add_one hlt'
  · intro j
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hker, zero_mul, Finset.sum_const_zero]

end Sigma5

end Lattice

section Bridge

/-! The common arithmetic and geometry interface. Columns of U are
integer directions in the kernel. Saturation of their span is not needed. -/
open MeasureTheory
namespace Sigma5

def Noninjective : Prop :=
  ¬ Function.Injective (fun x : {x : ℕ // 0 < x} => ∑ d ∈ x.val.divisors, d ^ 5)

variable {n p q s : ℕ}

structure Chart (D : Data n p q) (s : ℕ) where
  U : Fin n → Fin s → ℤ
  left : Fin s → Fin n → ℚ
  inverse : ∀ k l, ∑ i, left k i * (U i l : ℚ) = if k = l then 1 else 0
  null : ∀ j k, ∑ i, D.B j i * U i k = 0

namespace Chart

variable {D : Data n p q} (C : Chart D s)

def region : Set (Fin s → ℝ) := {x | ∀ i, |∑ k, (C.U i k : ℝ) * x k| < 1}

theorem independent (z : Fin s → ℤ) (hz : ∀ i, ∑ k, C.U i k * z k = 0) : z = 0 := by
  have hq (i) : ∑ k, (C.U i k : ℚ) * (z k : ℚ) = 0 := by exact_mod_cast hz i
  funext k
  have h : ∑ i, C.left k i * (∑ l, (C.U i l : ℚ) * (z l : ℚ)) = 0 := by simp [hq]
  simp_rw [Finset.mul_sum, ← mul_assoc] at h
  rw [Finset.sum_comm] at h
  simp_rw [← Finset.sum_mul, C.inverse] at h
  simpa using h

theorem noninjective (hv : 1 < volume C.region) : Noninjective := by
  obtain ⟨z, hz, hs, hk⟩ := ternary_of_volume D.B C.U C.independent C.null hv
  exact not_injective_of_kernel D z hz hs hk

end Chart
end Sigma5

end Bridge

section Grid

open MeasureTheory Finset

namespace Sigma5

/-- A lower sum over disjoint half-open intervals. The intervals need not
cover any prescribed compact set. No limiting argument is assumed. -/
structure Grid where
  k : ℕ
  a : Fin k → ℝ
  b : Fin k → ℝ
  h : Fin k → ℝ
  hab : ∀ i, a i ≤ b i
  disj : ∀ i j, i ≠ j → b i ≤ a j ∨ b j ≤ a i

namespace Grid

variable (G : Grid)

noncomputable def mass : ℝ := ∑ i, (G.b i - G.a i) * G.h i

theorem sq_le (i : Fin G.k) {t : ℝ} (ht : t ∈ Set.Ioc (G.a i) (G.b i)) :
    t^2 ≤ max ((G.a i)^2) ((G.b i)^2) := by
  rcases le_total 0 t with h | h
  · exact (pow_le_pow_left₀ h ht.2 2).trans (le_max_right _ _)
  · apply le_trans _ (le_max_left _ _)
    simpa using pow_le_pow_left₀ (neg_nonneg.mpr h) (neg_le_neg ht.1.le) 2

theorem le_sq (i : Fin G.k) {t : ℝ} (ht : t ∈ Set.Ioc (G.a i) (G.b i)) :
    (max (max (G.a i) (-G.b i)) 0)^2 ≤ t^2 := by
  have h : max (max (G.a i) (-G.b i)) 0 ≤ |t| := by
    exact max_le (max_le (ht.1.le.trans (le_abs_self t))
      ((neg_le_neg ht.2).trans (neg_le_abs t))) (abs_nonneg t)
  simpa using pow_le_pow_left₀ (le_max_right _ _) h 2

theorem bound (f : ℝ → ℝ) (hf : Integrable f) (hn : ∀ t, 0 ≤ f t)
    (hb : ∀ i t, t ∈ Set.Ioc (G.a i) (G.b i) → G.h i ≤ f t) :
    G.mass ≤ ∫ t, f t := by
  let d (i : Fin G.k) := Set.Ioc (G.a i) (G.b i)
  let g (i) := (d i).indicator (fun _ => G.h i)
  have hint (i) : Integrable (g i) := by
    apply (integrable_indicator_iff measurableSet_Ioc).mpr
    exact integrableOn_const (by simp)
  have hi (i) : (∫ t, g i t) = (G.b i - G.a i) * G.h i := by
    unfold g d
    rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real,
        Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (G.hab i)), smul_eq_mul]
  unfold mass
  simp_rw [← hi]
  rw [← integral_finsetSum _ (fun i _ => hint i)]
  apply integral_mono (integrable_finsetSum _ (fun i _ => hint i)) hf
  intro t
  change (∑ i, g i t) ≤ f t
  by_cases ht : ∃ i, t ∈ d i
  · obtain ⟨i, hit⟩ := ht
    rw [Finset.sum_eq_single_of_mem i (mem_univ _) ?_]
    · exact (Set.indicator_of_mem hit _).trans_le (hb i t hit)
    intro j _ hji
    apply Set.indicator_of_notMem
    intro hjt
    rcases G.disj j i hji with h | h
    · exact (not_lt.mpr (hjt.2.trans h)) hit.1
    · exact (not_lt.mpr (hit.2.trans h)) hjt.1
  · push Not at ht
    simpa only [g, Set.indicator_of_notMem (ht _), sum_const_zero] using hn t

end Grid
end Sigma5

end Grid

section Soft

/-!
# Log-concavity for the Gaussian comparison

The hard and soft factors as well as their pullbacks and products satisfy
the same multiplicative inequality at every strict convex combination.
-/

open scoped ENNReal

namespace Sigma5

noncomputable def soft (c r t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(max (c * t^2 - r) 0)))

theorem soft_neg (c r t : ℝ) : soft c r (-t) = soft c r t := by
  simp [soft]

theorem soft_le_one (c r t : ℝ) : soft c r t ≤ 1 := by
  have h : Real.exp (-(max (c * t^2 - r) 0)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _))
  simpa only [soft, ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal h

theorem soft_measurable (c r : ℝ) : Measurable (soft c r) := by
  unfold soft
  apply Measurable.ennreal_ofReal
  apply Continuous.measurable
  fun_prop

theorem soft_zero (c : ℝ) {r : ℝ} (hr : 0 ≤ r) : soft c r 0 = 1 := by
  simp [soft, max_eq_right (neg_nonpos.mpr hr)]

def LC {E : Type*} [Add E] [SMul ℝ E] (f : E → ℝ≥0∞) : Prop :=
  ∀ a : ℝ, 0 < a → a < 1 → ∀ x y : E,
    f x ^ (1-a) * f y ^ a ≤ f ((1-a) • x + a • y)

theorem LC.mul {E : Type*} [Add E] [SMul ℝ E] {f g : E → ℝ≥0∞}
    (hf : LC f) (hg : LC g) : LC (fun x => f x * g x) := by
  intro a ha ha' x y
  rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr ha'.le),
    ENNReal.mul_rpow_of_nonneg _ _ ha.le, mul_mul_mul_comm]
  exact mul_le_mul' (hf a ha ha' x y) (hg a ha ha' x y)

theorem LC.comp {E F : Type*} [AddCommMonoid E] [Module ℝ E]
    [AddCommMonoid F] [Module ℝ F] {f : E → ℝ≥0∞}
    (hf : LC f) (L : F →ₗ[ℝ] E) : LC (fun x => f (L x)) := by
  intro a ha ha' x y
  simp only [map_add, map_smul]
  exact hf a ha ha' (L x) (L y)

theorem LC.prod {ι E : Type*} [Fintype ι] [Add E] [SMul ℝ E]
    {f : ι → E → ℝ≥0∞} (hf : ∀ i, LC (f i)) : LC (fun x => ∏ i, f i x) := by
  intro a ha ha' x y
  dsimp only
  rw [← ENNReal.prod_rpow_of_nonneg (sub_nonneg.mpr ha'.le),
    ← ENNReal.prod_rpow_of_nonneg ha.le, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod fun i _ => hf i a ha ha' x y

theorem lc_soft {c : ℝ} (hc : 0 ≤ c) (r : ℝ) : LC (soft c r) := by
  intro a ha ha' x y
  have hb : 0 ≤ 1 - a := sub_nonneg.mpr ha'.le
  have hsq : c * ((1-a)*x + a*y)^2 - r ≤
      (1-a) * (c*x^2-r) + a * (c*y^2-r) := by
    linarith only [mul_nonneg (mul_nonneg hc (mul_nonneg ha.le hb)) (sq_nonneg (x-y))]
  have h : max (c * ((1-a)*x + a*y)^2 - r) 0 ≤
      (1-a)*max (c*x^2-r) 0 + a*max (c*y^2-r) 0 := by
    refine max_le (hsq.trans ?_) ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)
        (mul_le_mul_of_nonneg_left (le_max_left _ _) ha.le)
    · exact add_nonneg (mul_nonneg hb (le_max_right _ _))
        (mul_nonneg ha.le (le_max_right _ _))
  unfold soft
  rw [smul_eq_mul, smul_eq_mul, ENNReal.ofReal_rpow_of_pos (Real.exp_pos _),
    ENNReal.ofReal_rpow_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  linarith only [h]

theorem lc_hard : LC (fun t : ℝ => if |t| < 1 then (1 : ℝ≥0∞) else 0) := by
  intro a ha ha' x y
  dsimp only
  have hb : 0 < 1 - a := sub_pos.mpr ha'
  by_cases hx : |x| < 1
  · by_cases hy : |y| < 1
    · have h : |(1-a) • x + a • y| < 1 := by
        rw [smul_eq_mul, smul_eq_mul]
        apply lt_of_le_of_lt (abs_add_le _ _)
        rw [abs_mul, abs_mul, abs_of_pos hb, abs_of_pos ha]
        linarith only [mul_lt_mul_of_pos_left hx hb, mul_lt_mul_of_pos_left hy ha]
      simp only [hx, hy, h, ↓reduceIte, ENNReal.one_rpow, one_mul, le_refl]
    · rw [ite_eq_right hy, ENNReal.zero_rpow_of_pos ha, mul_zero]
      exact zero_le
  · rw [ite_eq_right hx, ENNReal.zero_rpow_of_pos hb, zero_mul]
    exact zero_le

end Sigma5

end Soft

section SoftMass

/-!
# A finite certificate for the mass of a soft factor

The factor is a Gaussian capped at height one. A grid lower-bounds
the mass removed by this cap, while the full Gaussian integral is exact.
-/

open MeasureTheory
open scoped ENNReal

namespace Sigma5

structure MassCert (c r : ℝ) extends Grid where
  height : ∀ i, h i ≤ Real.exp (r - c * max ((a i)^2) ((b i)^2)) - 1
  total : Real.exp r * Real.sqrt (Real.pi / c) ≤ 2 + toGrid.mass

theorem MassCert.bound {c r : ℝ} (M : MassCert c r) (hc : 0 < c) :
    (∫⁻ t, soft c r t) ≤ 2 := by
  let g := fun t : ℝ => Real.exp r * Real.exp (-c * t^2)
  let f := fun t : ℝ => Real.exp (-(max (c * t^2 - r) 0))
  have hg : Integrable g := (integrable_exp_neg_mul_sq hc).const_mul _
  have heq (t : ℝ) : g t = Real.exp (r - c * t^2) := by
    unfold g
    rw [← Real.exp_add, neg_mul, sub_eq_add_neg]
  have hfg (t : ℝ) : f t ≤ g t := by
    rw [heq, ← neg_sub]
    exact Real.exp_le_exp.mpr (neg_le_neg (le_max_left _ _))
  have hp : 0 ≤ᵐ[volume] f := ae_of_all _ fun t => (Real.exp_pos _).le
  have hf : Integrable f :=
    hg.mono_nonneg (show Continuous f by unfold f; fun_prop).aestronglyMeasurable hp
      (ae_of_all _ hfg)
  have hd : M.toGrid.mass ≤ ∫ t, g t - f t := by
    refine M.toGrid.bound _ (hg.sub hf) (fun t => sub_nonneg.mpr (hfg t)) ?_
    intro i t ht
    apply (M.height i).trans
    rw [heq]
    exact sub_le_sub (Real.exp_le_exp.mpr
      (sub_le_sub_left (mul_le_mul_of_nonneg_left (M.toGrid.sq_le i ht) hc.le) r))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_right _ _)))
  have hmass : (∫ t, g t) = Real.exp r * Real.sqrt (Real.pi / c) := by
    unfold g
    rw [integral_const_mul, integral_gaussian]
  rw [integral_sub hg hf, hmass] at hd
  have h : (∫ t, f t) ≤ 2 := by linarith only [hd, M.total]
  change (∫⁻ t, ENNReal.ofReal (f t)) ≤ 2
  rw [← ofReal_integral_eq_lintegral_ofReal hf hp, ← ENNReal.ofReal_ofNat 2]
  exact ENNReal.ofReal_le_ofReal h

end Sigma5

end SoftMass

section Cost

/-! A finite upper certificate for the expected soft penalty of a Gaussian.
The full quadratic moment is exact. A lower sum for the capped quadratic
therefore controls the excess over the cap, with no truncated tail error. -/

open MeasureTheory ProbabilityTheory

namespace Sigma5

structure CostCert (c r v loss : ℝ) where
  grid : Grid
  height : 0 < v → ∀ i : Fin grid.k,
    grid.h i ≤ min (c * (max (max (grid.a i) (-grid.b i)) 0) ^ 2) r *
      gaussianPDFReal 0 v.toNNReal (Real.sqrt (max ((grid.a i) ^ 2) ((grid.b i) ^ 2)))
  estimate : 0 < v → c * v - grid.mass ≤ loss
  degenerate : v = 0 → 0 ≤ loss

namespace CostCert

variable {c r v loss : ℝ}

private theorem mass_le (M : CostCert c r v loss) (hc : 0 < c) (hr : 0 ≤ r) (hv : 0 < v) :
    M.grid.mass ≤ ∫ t : ℝ, min (c * t ^ 2) r ∂gaussianReal 0 v.toNNReal := by
  have hn (t : ℝ) : 0 ≤ min (c * t ^ 2) r :=
    le_min (mul_nonneg hc.le (sq_nonneg _)) hr
  rw [integral_gaussianReal_eq_integral_smul (Real.toNNReal_pos.mpr hv).ne']
  simp only [smul_eq_mul]
  apply M.grid.bound
  · apply (integrable_gaussianPDFReal _ _).mul_bdd (c := r) (by fun_prop)
    apply ae_of_all
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (hn t)]
    exact min_le_right _ _
  · exact fun t => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (hn t)
  · intro i t ht
    have hsq := M.grid.sq_le i ht
    have hpdf : gaussianPDFReal 0 v.toNNReal
        (Real.sqrt (max ((M.grid.a i) ^ 2) ((M.grid.b i) ^ 2))) ≤
        gaussianPDFReal 0 v.toNNReal t := by
      simp only [gaussianPDFReal, sub_zero, Real.sq_sqrt ((sq_nonneg t).trans hsq)]
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsq) (by positivity)))
        (by positivity)
    rw [mul_comm]
    exact (M.height hv i).trans (mul_le_mul
      (min_le_min (mul_le_mul_of_nonneg_left (M.grid.le_sq i ht) hc.le) le_rfl)
      hpdf (gaussianPDFReal_nonneg _ _ _) (hn t))

theorem bound (M : CostCert c r v loss) (hc : 0 < c) (hr : 0 ≤ r) (hv : 0 ≤ v) :
    Integrable (fun t : ℝ => max (c * t ^ 2 - r) 0) (gaussianReal 0 v.toNNReal) ∧
    (∫ t : ℝ, max (c * t ^ 2 - r) 0 ∂gaussianReal 0 v.toNNReal) ≤ loss := by
  have hquad : Integrable (fun t : ℝ => c * t ^ 2) (gaussianReal 0 v.toNNReal) :=
    (memLp_id_gaussianReal' 2 (by simp)).integrable_sq.const_mul c
  have hcap : Integrable (fun t : ℝ => min (c * t ^ 2) r) (gaussianReal 0 v.toNNReal) :=
    hquad.inf (integrable_const r)
  have heq (t : ℝ) : max (c * t ^ 2 - r) 0 = c * t ^ 2 - min (c * t ^ 2) r := by
    rcases le_total (c * t ^ 2) r with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), min_eq_left h, sub_self]
    · rw [max_eq_left (sub_nonneg.mpr h), min_eq_right h]
  simp_rw [heq]
  refine ⟨hquad.sub hcap, ?_⟩
  rcases hv.eq_or_lt with h | h
  · subst v
    simpa [gaussianReal_zero_var, min_eq_left hr] using M.degenerate rfl
  have hsq : (∫ t : ℝ, t ^ 2 ∂gaussianReal 0 v.toNNReal) = v := by
    have hvar := variance_fun_id_gaussianReal (μ := 0) (v := v.toNNReal)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hvar
    simpa [integral_id_gaussianReal, max_eq_left hv] using hvar
  rw [integral_sub hquad hcap, integral_const_mul, hsq]
  exact (sub_le_sub_left (M.mass_le hc hr h) _).trans (M.estimate h)

end CostCert

end Sigma5

end Cost

section Bin

/-! One certificate for the upper end of a variance interval controls all
smaller variances. The proof also handles the degenerate Gaussian at zero. -/

open MeasureTheory ProbabilityTheory

namespace Sigma5

theorem CostCert.scale {c r V loss θ : ℝ} (M : CostCert c r V loss)
    (hc : 0 < c) (hr : 0 ≤ r) (hV : 0 ≤ V) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    Integrable (fun t : ℝ => max (c * t^2 - r) 0) (gaussianReal 0 (θ * V).toNNReal) ∧
    (∫ t, max (c * t^2 - r) 0 ∂gaussianReal 0 (θ * V).toNNReal) ≤ θ * loss := by
  obtain ⟨hint, hcost⟩ := M.bound hc hr hV
  have hmap : (gaussianReal 0 V.toNNReal).map (Real.sqrt θ * ·) =
      gaussianReal 0 (θ * V).toNNReal := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1
    apply NNReal.eq
    simp [Real.sq_sqrt h0, max_eq_left hV, max_eq_left (mul_nonneg h0 hV)]
  have hle (t : ℝ) : max (c * (Real.sqrt θ * t)^2 - r) 0 ≤ θ * max (c * t^2 - r) 0 := by
    apply max_le _ (mul_nonneg h0 (le_max_right _ _))
    rw [mul_pow, Real.sq_sqrt h0, mul_left_comm c θ]
    calc
      _ ≤ θ * (c * t^2) - θ * r :=
        sub_le_sub_left (mul_le_of_le_one_left hr h1) _
      _ ≤ _ := by
        rw [← mul_sub]
        exact mul_le_mul_of_nonneg_left (le_max_left _ _) h0
  have hscaled : Integrable (fun t : ℝ => max (c * (Real.sqrt θ * t)^2 - r) 0)
      (gaussianReal 0 V.toNNReal) := by
    apply (hint.const_mul θ).mono' (by fun_prop)
    apply ae_of_all
    intro t
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact hle t
  rw [← hmap, integrable_map_measure (by fun_prop) (by fun_prop),
    integral_map (by fun_prop) (by fun_prop)]
  refine ⟨hscaled, (integral_mono hscaled (hint.const_mul θ) hle).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hcost h0

end Sigma5

end Bin

section Marginal

/-! Linear marginals and the expected quadratic energy of a product of independent
standard real Gaussian measures. Both statements also cover dimension zero. -/

open MeasureTheory ProbabilityTheory WithLp

namespace Sigma5

theorem gaussian_map_linear {s : ℕ} (L : (Fin s → ℝ) →ₗ[ℝ] ℝ) :
    Measure.map L (Measure.pi (fun _ : Fin s => gaussianReal 0 1)) =
      gaussianReal 0 ((∑ j, (L (Pi.single j 1)) ^ 2).toNNReal) := by
  let A : StrongDual ℝ (EuclideanSpace ℝ (Fin s)) :=
    L.toContinuousLinearMap.comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin s => ℝ)).toContinuousLinearMap
  have hnorm : ‖A‖ ^ 2 = ∑ i, (L (Pi.single i 1)) ^ 2 := by
    rw [(EuclideanSpace.basisFun (Fin s) ℝ).norm_dual]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [EuclideanSpace.basisFun_apply]
    rfl
  change Measure.map (A ∘ (toLp 2)) (Measure.pi (fun _ : Fin s => gaussianReal 0 1)) = _
  rw [← Measure.map_map A.continuous.measurable (by fun_prop), map_pi_eq_stdGaussian,
    IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian,
    hnorm]

private lemma gaussian_coordinate_integrable {s : ℕ} (j : Fin s) :
    Integrable (fun x : Fin s → ℝ => (x j) ^ 2 / 2)
      (Measure.pi (fun _ : Fin s => gaussianReal 0 1)) := by
  apply integrable_comp_eval (X := fun _ : Fin s => ℝ)
    (μ := fun _ : Fin s => gaussianReal 0 1) (i := j) (f := fun x : ℝ => x ^ 2 / 2)
  exact (memLp_id_gaussianReal' 2 (by simp)).integrable_sq.div_const 2

theorem gaussian_energy_integrable (s : ℕ) :
    Integrable (fun x : Fin s → ℝ => ∑ j, ((x j) ^ 2 / 2))
      (Measure.pi (fun _ : Fin s => gaussianReal 0 1)) := by
  exact integrable_finsetSum _ fun j _ => gaussian_coordinate_integrable j

theorem gaussian_energy (s : ℕ) :
    (∫ x : Fin s → ℝ, ∑ j, ((x j) ^ 2 / 2)
      ∂Measure.pi (fun _ : Fin s => gaussianReal 0 1)) = (s : ℝ) / 2 := by
  have hsq : (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1) = 1 := by
    have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at h
    simpa [integral_id_gaussianReal] using h
  rw [integral_finsetSum _ (fun j _ => gaussian_coordinate_integrable j)]
  have hj (j : Fin s) : (∫ x : Fin s → ℝ, (x j) ^ 2 / 2
      ∂Measure.pi (fun _ : Fin s => gaussianReal 0 1)) = 1 / 2 := by
    rw [integral_comp_eval (X := fun _ : Fin s => ℝ)
      (μ := fun _ : Fin s => gaussianReal 0 1) (i := j)
      (f := fun x : ℝ => x ^ 2 / 2) (by fun_prop), integral_div, hsq]
  simp_rw [hj]
  simp [div_eq_mul_inv]

end Sigma5

end Marginal

section Gibbs

/-!
The exponential Jensen step in the Gaussian section bound.  No independence
of the coordinate losses is needed, only a bound on each expectation.
-/

open MeasureTheory

namespace Sigma5

theorem gibbs_lower {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ)
    (hg : Integrable g μ) (he : Integrable (fun x => Real.exp (g x)) μ) :
    Real.exp (∫ x, g x ∂μ) ≤ ∫ x, Real.exp (g x) ∂μ :=
  convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hg he

theorem gibbs_lower_sum {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (μ : Measure Ω) [IsProbabilityMeasure μ] (C : ℝ)
    (f : Fin n → Ω → ℝ) (cost : Fin n → ℝ)
    (hf : ∀ i, Integrable (f i) μ)
    (hc : ∀ i, (∫ x, f i x ∂μ) ≤ cost i)
    (he : Integrable (fun x => Real.exp (C - ∑ i, f i x)) μ) :
    Real.exp (C - ∑ i, cost i) ≤ ∫ x, Real.exp (C - ∑ i, f i x) ∂μ := by
  have hs : Integrable (fun x => ∑ i, f i x) μ :=
    integrable_finsetSum Finset.univ (fun i _ => hf i)
  have hC : Integrable (fun _ : Ω => C) μ := integrable_const C
  refine le_trans ?_ (gibbs_lower μ (fun x => C - ∑ i, f i x) (hC.sub hs) he)
  apply Real.exp_le_exp.mpr
  rw [integral_sub hC hs, integral_finsetSum _ (fun i _ => hf i)]
  simpa using sub_le_sub_left (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hc i)) C

end Sigma5

end Gibbs

section Transport

/-!
# Changing variables and applying Jensen to nonnegative integrals

The Jacobian identity and the lower bound both allow infinite integrals.
-/

open MeasureTheory
open scoped ENNReal

namespace Sigma5

theorem lintegral_linear_change {s : ℕ}
    (T : (Fin s → ℝ) ≃ₗ[ℝ] (Fin s → ℝ))
    (f : (Fin s → ℝ) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f x) =
      ENNReal.ofReal |(T : (Fin s → ℝ) →ₗ[ℝ] (Fin s → ℝ)).det| * ∫⁻ x, f (T x) := by
  let L := (T : (Fin s → ℝ) →ₗ[ℝ] (Fin s → ℝ))
  have hn : L.det ≠ 0 := by
    unfold L
    rw [← LinearEquiv.coe_det]
    exact Units.ne_zero _
  have hp := abs_pos.mpr hn
  have hm : Measurable L := L.continuous_of_finiteDimensional.measurable
  change (∫⁻ x, f x) = ENNReal.ofReal |L.det| * ∫⁻ x, f (L x)
  rw [← lintegral_map hf hm, Real.map_linearMap_volume_pi_eq_smul_volume_pi hn,
    lintegral_smul_measure, smul_eq_mul, abs_inv, ENNReal.ofReal_inv_of_pos hp, ← mul_assoc,
    ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top, one_mul]

theorem gibbs_lintegral {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g : Ω → ℝ) (hg : Integrable g μ) :
    ENNReal.ofReal (Real.exp (∫ x, g x ∂μ)) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ := by
  have hp : 0 ≤ᵐ[μ] (fun x => Real.exp (g x)) :=
    Filter.Eventually.of_forall fun x => (Real.exp_pos (g x)).le
  rcases eq_or_lt_of_le (le_top : (∫⁻ x, ENNReal.ofReal (Real.exp (g x)) ∂μ) ≤ ∞) with h | h
  · exact h.symm ▸ le_top
  · have he : Integrable (fun x => Real.exp (g x)) μ :=
      ⟨hg.aemeasurable.exp.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hp).mpr h⟩
    rw [← ofReal_integral_eq_lintegral_ofReal he hp]
    exact ENNReal.ofReal_le_ofReal (gibbs_lower μ g hg he)

end Sigma5

end Transport

section Density

/-!
The product of standard real Gaussians has the corresponding product density.
Thus an exponential tilt by half the squared length cancels the Gaussian weight.
-/

open MeasureTheory ProbabilityTheory

namespace Sigma5

theorem gaussian_pi_withDensity (s : ℕ) :
    Measure.pi (fun _ : Fin s => gaussianReal 0 1) =
      volume.withDensity (fun x : Fin s → ℝ =>
        ENNReal.ofReal (∏ j, gaussianPDFReal 0 1 (x j))) := by
  apply Measure.pi_eq
  intro t ht
  rw [withDensity_apply _ (MeasurableSet.univ_pi ht), volume_pi, Measure.restrict_pi_pi,
    ← ofReal_integral_eq_lintegral_ofReal]
  · rw [integral_fintype_prod_eq_prod (fun _ : Fin s => gaussianPDFReal 0 1),
      ENNReal.ofReal_prod_of_nonneg]
    · exact Finset.prod_congr rfl fun j _ =>
        (gaussianReal_apply_eq_integral 0 one_ne_zero (t j)).symm
    · exact fun _ _ => integral_nonneg (gaussianPDFReal_nonneg 0 1)
  · exact Integrable.fintype_prod (fun _ => (integrable_gaussianPDFReal 0 1).restrict)
  · exact ae_of_all _ (fun x => Finset.prod_nonneg (fun j _ => gaussianPDFReal_nonneg 0 1 (x j)))

private theorem gaussian_density_cancel {s : ℕ} (x : Fin s → ℝ) (p : ℝ) :
    (∏ j, gaussianPDFReal 0 1 (x j)) * Real.exp ((∑ j, (x j) ^ 2 / 2) - p) =
      (1 / Real.sqrt (2 * Real.pi)) ^ s * Real.exp (-p) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, neg_zero, add_zero, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_sum, mul_assoc,
    ← Real.exp_add, neg_div, Finset.sum_neg_distrib, one_div, sub_eq_add_neg, neg_add_cancel_left]

theorem lintegral_gaussian_density {s : ℕ} (penalty : (Fin s → ℝ) → ℝ)
    (hp : Measurable penalty) :
    (∫⁻ x, ENNReal.ofReal (Real.exp ((∑ j, (x j) ^ 2 / 2) - penalty x))
      ∂(Measure.pi (fun _ : Fin s => gaussianReal 0 1))) =
      ENNReal.ofReal ((1 / Real.sqrt (2 * Real.pi)) ^ s) *
        ∫⁻ x, ENNReal.ofReal (Real.exp (-penalty x)) := by
  rw [gaussian_pi_withDensity,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop),
    ← lintegral_const_mul _ (by fun_prop)]
  apply lintegral_congr
  intro x
  rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Finset.prod_nonneg (fun j _ =>
    gaussianPDFReal_nonneg 0 1 (x j))), gaussian_density_cancel, ENNReal.ofReal_mul (by positivity)]

end Sigma5

end Density

section Energy

/-! The multivariate integral estimate. The scalar bounds used here
are discharged using CostCert in the final theorem. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Sigma5

variable {s n : ℕ}

noncomputable def varianceOf (L : (Fin s → ℝ) →ₗ[ℝ] ℝ) : ℝ :=
  ∑ j, (L (Pi.single j 1))^2

theorem varianceOf_nonneg (L : (Fin s → ℝ) →ₗ[ℝ] ℝ) : 0 ≤ varianceOf L :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

noncomputable def normConst : ℝ := 1 / Real.sqrt (2 * Real.pi)

theorem normConst_pos : 0 < normConst := by unfold normConst; positivity

noncomputable def jac (T : (Fin s → ℝ) ≃ₗ[ℝ] (Fin s → ℝ)) : ℝ :=
  |T.toLinearMap.det|

theorem jac_pos (T : (Fin s → ℝ) ≃ₗ[ℝ] (Fin s → ℝ)) : 0 < jac T := by
  apply abs_pos.mpr
  rw [← LinearEquiv.coe_det]
  exact Units.ne_zero _

theorem exp_penalty (L : Fin n → (Fin s → ℝ) →ₗ[ℝ] ℝ)
    (c r : Fin n → ℝ) (x : Fin s → ℝ) :
    ENNReal.ofReal (Real.exp (-(∑ i, max (c i * (L i x)^2 - r i) 0))) =
    ∏ i, soft (c i) (r i) (L i x) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg]
  · rfl
  · exact fun i _ => (Real.exp_pos _).le

def ScalarBound (c r v loss : ℝ) : Prop :=
  Integrable (fun t : ℝ => max (c * t^2 - r) 0) (gaussianReal 0 v.toNNReal) ∧
  (∫ t, max (c * t^2 - r) 0 ∂gaussianReal 0 v.toNNReal) ≤ loss

theorem weighted_integral (L : Fin n → (Fin s → ℝ) →ₗ[ℝ] ℝ)
    (c r loss : Fin n → ℝ)
    (hcost : ∀ i, ScalarBound (c i) (r i) (varianceOf (L i)) (loss i)) :
    ENNReal.ofReal (Real.exp ((s:ℝ)/2 - ∑ i, loss i)) ≤
      ENNReal.ofReal (normConst ^ s) * ∫⁻ x, ∏ i, soft (c i) (r i) (L i x) := by
  let μ := Measure.pi (fun _ : Fin s => gaussianReal 0 1)
  let f (i : Fin n) (t : ℝ) := max (c i * t^2 - r i) 0
  let P (x : Fin s → ℝ) := ∑ i, f i (L i x)
  let E (x : Fin s → ℝ) := ∑ j, ((x j)^2/2)
  have ml (i) := (L i).continuous_of_finiteDimensional.measurable
  have mf (i) : Measurable (f i) := by unfold f; fun_prop
  have mp : Measurable P := by
    exact Finset.measurable_sum _ fun i _ => (mf i).comp (ml i)
  have aux (i) : Integrable (f i) (Measure.map (L i) μ) ∧
      (∫ t, f i t ∂Measure.map (L i) μ) ≤ loss i := by
    unfold μ
    rw [gaussian_map_linear]
    exact hcost i
  have int (i) : Integrable (fun x => f i (L i x)) μ :=
    (aux i).1.comp_measurable (ml i)
  have ip : Integrable P μ := integrable_finsetSum _ fun i _ => int i
  have ie : Integrable E μ := gaussian_energy_integrable s
  have lossBound : (∫ x, P x ∂μ) ≤ ∑ i, loss i := by
    unfold P
    rw [integral_finsetSum _ fun i _ => int i]
    refine Finset.sum_le_sum fun i _ => ?_
    exact (integral_map (ml i).aemeasurable (mf i).aestronglyMeasurable).symm.trans_le (aux i).2
  have h := gibbs_lintegral μ (fun x => E x - P x) (ie.sub ip)
  rw [integral_sub ie ip] at h
  have hE : (∫ x, E x ∂μ) = (s:ℝ)/2 := gaussian_energy s
  rw [hE] at h
  refine (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
    (sub_le_sub_left lossBound _))).trans (h.trans_eq ?_)
  refine (lintegral_gaussian_density P mp).trans ?_
  exact congrArg (_ * ·) (lintegral_congr (exp_penalty L c r))

end Sigma5

end Energy

section Transcript

/-!
Convert the integer product comparison in the transcript into a strict
inequality between the corresponding rescaled real products.
-/

namespace Sigma5

theorem transcript_slack {n m s : ℕ} (H : Fin n → ℕ) (D : Fin m → ℕ)
    (hs : n - m ≤ s)
    (h : 2 ^ (2 * (n - m) + 12 * m) * (∏ i, H i) > 2 ^ (16 * n) * (∏ j, D j)) :
    (∏ j, (D j : ℝ) / 4096) < 4 ^ s * (∏ i, (H i : ℝ) / 65536) := by
  have hr : (2 : ℝ) ^ (16 * n) * (∏ j, (D j : ℝ)) <
      2 ^ (2 * (n - m) + 12 * m) * (∏ i, (H i : ℝ)) := by
    exact_mod_cast h
  rw [pow_add, pow_mul, pow_mul, pow_mul] at hr
  norm_num at hr
  simp only [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← mul_div_assoc, div_lt_div_iff₀ (pow_pos (by norm_num) _) (pow_pos (by norm_num) _),
    mul_comm _ (65536 ^ n), mul_right_comm _ _ (4096 ^ m)]
  refine hr.trans_le (mul_le_mul_of_nonneg_right ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hs)
      (pow_nonneg (by norm_num) _)
  · exact Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _

end Sigma5

end Transcript

section Input

/-! All fields passed from the external verifier are specified here.
The row and column corrections only need to exist, and need not minimize
the residual. There is no input field for a dense matrix of kernel vectors,
the rank, any minor, any Gaussian integral or any volume. -/

namespace Sigma5
open Matrix

structure Bins (b : ℕ) where
  a : ℝ
  ha : 0 < a
  L : Fin b → ℝ
  hL : ∀ j, 0 < L j
  c : Fin b → ℝ
  r : Fin b → ℝ
  u : Fin b → ℕ
  loss : Fin b → ℝ
  hc : ∀ j, 0 < c j
  hr : ∀ j, 0 ≤ r j
  hu : ∀ j, 0 < u j
  mass : ∀ j, MassCert (c j) (r j)
  cost : ∀ j, CostCert (c j) (r j) (a^2 * L j) (loss j)
  scalar : ∀ j, 2 * loss j ≤ L j *
    (1 + 2 * Real.log a - Real.log 4 - 2 * Real.log normConst - Real.log ((u j : ℝ) / 65536))

structure SparseInput (n p q m b : ℕ) where
  data : Data n p q
  B : Matrix (Fin m) (Fin n) ℤ
  covered : ∀ j, (∀ i, data.B j i = 0) ∨ ∃ h, ∀ i, data.B j i = B h i
  tab : Bins b
  bin : Fin n → Fin b
  H : Fin n → ℕ
  D : Fin m → ℕ
  hD : ∀ j, 4096 ≤ D j
  old : ∀ i, tab.u (bin i) ≤ H i
  col : ∀ i, ∃ v : Fin m → ℝ,
    (∑ k, ((if i = k then (1:ℝ) else 0) - ∑ j, v j * (B j k : ℝ))^2) ≤ tab.L (bin i)
  row : ∀ i, ∃ v : Fin m → ℝ, (∀ j, i ≤ j → v j = 0) ∧
    (∑ k, ((H k : ℝ)/65536) * ((B i k : ℝ) - ∑ j, v j * (B j k : ℝ))^2) ≤
      (D i : ℝ)/4096
  check : 2^(2*(n-m)+12*m) * (∏ i, tab.u (bin i)) > 2^(16*n) * (∏ j, D j)

namespace SparseInput

variable {n p q m b : ℕ} (I : SparseInput n p q m b)

noncomputable def w (k : Fin n) : ℝ := (I.tab.u (I.bin k) : ℝ)/65536
noncomputable def d (j : Fin m) : ℝ := (I.D j : ℝ)/4096

theorem hw (i : Fin n) : 0 < I.w i := div_pos (Nat.cast_pos.mpr (I.tab.hu _)) (by norm_num)

theorem hd (j : Fin m) : 1 ≤ I.d j := by
  unfold d
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 4096), one_mul]
  exact_mod_cast I.hD j

theorem hprod : 0 < ∏ j, I.d j :=
  Finset.prod_pos fun j _ => zero_lt_one.trans_le (I.hd j)

theorem residual (i : Fin m) : ∃ v : Fin m → ℝ, (∀ j, i ≤ j → v j = 0) ∧
    (∑ k, I.w k * ((I.B i k : ℝ) - ∑ j, v j * (I.B j k : ℝ))^2) ≤ I.d i := by
  obtain ⟨v,hv,h⟩ := I.row i
  refine ⟨v,hv,le_trans ?_ h⟩
  refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (I.old k)) (by positivity)

theorem slack {s : ℕ} (hs : n - m ≤ s) :
    (∏ j, I.d j) < 4^s * (∏ i, I.w i) :=
  transcript_slack _ _ hs I.check

end SparseInput
end Sigma5

end Input

section Kernel

/-!
# Integral coordinates for the kernel

The image of an integral matrix is a free abelian group. Splitting onto that
image gives a basis of the ambient lattice whose first block spans the kernel.
We keep both directions of the change of coordinates as integer matrices.
-/

namespace Sigma5

open Matrix

private theorem gram_unit {s r n : ℕ}
    (W : Matrix (Fin n) (Fin s ⊕ Fin r) ℤ) (V : Matrix (Fin s ⊕ Fin r) (Fin n) ℤ)
    (hV : V * W = 1) (hW : W * V = 1) : IsUnit (Wᵀ * W).det := by
  have h : (Wᵀ * W) * (V * Vᵀ) = 1 := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc W, hW, Matrix.one_mul,
      ← Matrix.transpose_mul, hV, Matrix.transpose_one]
  exact isUnit_iff_dvd_one.mpr ⟨(V * Vᵀ).det, by rw [← Matrix.det_mul, h, Matrix.det_one]⟩

private theorem complement_det {s r n : ℕ}
    (E : Matrix (Fin r) (Fin n) ℤ) (h : (E * Eᵀ).det ≠ 0)
    (U : Matrix (Fin n) (Fin s) ℤ) (P : Matrix (Fin n) (Fin r) ℤ)
    (V : Matrix (Fin s ⊕ Fin r) (Fin n) ℤ)
    (hU : E * U = 0) (hV : fromCols U P * V = 1) : (E * P).det ≠ 0 := by
  have hf : E * Eᵀ = (E * P) * (V.toRows₂ * Eᵀ) := by
    calc
      _ = E * (fromCols U P * V) * Eᵀ := by rw [hV, Matrix.mul_one]
      _ = _ := by
        rw [← Matrix.mul_assoc, Matrix.mul_fromCols, hU, ← Matrix.fromRows_toRows V,
          Matrix.fromCols_mul_fromRows, Matrix.zero_mul, zero_add, Matrix.mul_assoc]
        rfl
  intro hz
  apply h
  rw [hf, Matrix.det_mul, hz, zero_mul]

/-- The kernel and the image have integral bases. Use the splitting to lift
the image basis and concatenate it with the kernel basis. -/
private theorem split_coordinates {r n : ℕ} (E : Matrix (Fin r) (Fin n) ℤ)
    (hr : E.rank = r) :
    ∃ s, ∃ T : (Fin s ⊕ Fin r → ℤ) ≃ₗ[ℤ] (Fin n → ℤ),
      ∀ j : Fin s, E.mulVecLin (T (Pi.single (Sum.inl j) 1)) = 0 := by
  let f := E.mulVecLin
  let g := f.rangeRestrict
  obtain ⟨l, hl⟩ := g.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨e, _, he⟩ :=
    (LinearMap.exact_subtype_ker_map g).splitSurjectiveEquiv
      (Submodule.subtype_injective _) ⟨l, hl⟩
  let s := Module.finrank ℤ (LinearMap.ker g)
  let ek := (Module.finBasis ℤ (LinearMap.ker g)).equivFun.symm
  let er := (Module.finBasisOfFinrankEq ℤ (LinearMap.range f) hr).equivFun.symm
  let A := LinearEquiv.sumArrowLequivProdArrow (Fin s) (Fin r) ℤ ℤ
  let T := A.trans ((ek.prodCongr er).trans e.symm)
  refine ⟨s, T, ?_⟩
  intro j
  have htail : (A (Pi.single (Sum.inl j) 1)).2 = 0 := by
    funext i
    simp [A]
  have hz : g (T (Pi.single (Sum.inl j) 1)) = 0 := by
    rw [he]
    change (e (T (Pi.single (Sum.inl j) 1))).2 = 0
    simp only [T, LinearEquiv.trans_apply,
      LinearEquiv.apply_symm_apply, LinearEquiv.prodCongr_apply, htail, map_zero]
  exact congrArg Subtype.val hz

theorem exists_kernel_chart {r n : ℕ} (E : Matrix (Fin r) (Fin n) ℤ)
    (h : ((E.map Int.cast : Matrix (Fin r) (Fin n) ℝ) *
      (E.map Int.cast : Matrix (Fin r) (Fin n) ℝ)ᵀ).det ≠ 0) :
    ∃ s, n = s + r ∧ ∃ U : Matrix (Fin n) (Fin s) ℤ, ∃ P : Matrix (Fin n) (Fin r) ℤ,
      E * U = 0 ∧ IsUnit ((fromCols U P)ᵀ * fromCols U P).det ∧ (E * P).det ≠ 0 ∧
      ∃ V : Matrix (Fin s ⊕ Fin r) (Fin n) ℤ, V * fromCols U P = 1 ∧ fromCols U P * V = 1 := by
  have hint : (E * Eᵀ).det ≠ 0 := by
    intro hz
    apply h
    have hd := (Int.castRingHom ℝ).map_det (E * Eᵀ)
    rw [hz, map_zero] at hd
    change (0 : ℝ) = ((E * Eᵀ).map (Int.castRingHom ℝ)).det at hd
    rw [Matrix.map_mul] at hd
    exact hd.symm
  have hr : E.rank = r := by
    refine le_antisymm E.rank_le_height ?_
    have he := Matrix.rank_mul_le_left E Eᵀ
    rwa [Matrix.rank_of_det_ne_zero hint, Fintype.card_fin] at he
  obtain ⟨s, T, hT⟩ := split_coordinates E hr
  let W := LinearMap.toMatrix' T.toLinearMap
  let V := LinearMap.toMatrix' T.symm.toLinearMap
  have hV : V * W = 1 := by
    unfold V W
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  have hW : W * V = 1 := by
    unfold V W
    rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  have hU : E * W.toCols₁ = 0 := by
    ext i j
    exact congrFun (hT j) i
  refine ⟨s, ?_, W.toCols₁, W.toCols₂, hU, ?_, ?_, V, ?_, ?_⟩
  · simpa only [Module.finrank_pi, Fintype.card_sum, Fintype.card_fin] using T.symm.finrank_eq
  · rw [Matrix.fromCols_toCols]
    exact gram_unit W V hV hW
  · exact complement_det E hint _ _ V hU (by rwa [Matrix.fromCols_toCols])
  · rwa [Matrix.fromCols_toCols]
  · rwa [Matrix.fromCols_toCols]

end Sigma5

end Kernel

section Covolume

/-! Comparing squared covolumes by an integral completion of kernel columns. -/

namespace Sigma5

open Matrix

private theorem gram_pos_of_left_inverse {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℤ) (B : Matrix n m ℤ) (h : B * A = 1) :
    0 < (Aᵀ * A).det := by
  have inj : Function.Injective A.mulVec := by
    intro x y hxy
    have h' := congrArg B.mulVec hxy
    simpa only [mulVec_mulVec, h, one_mulVec] using h'
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact (PosDef.conjTranspose_mul_self A inj).det_pos

private theorem cast_det_product {m n : Type*} [Fintype m] [Fintype n] [DecidableEq m]
    (A : Matrix m n ℤ) (B : Matrix n m ℤ) :
    ((A * B).det : ℝ) = (A.map Int.cast * B.map Int.cast : Matrix m m ℝ).det := by
  rw [Int.cast_det]
  exact congrArg Matrix.det (Matrix.map_mul (L := A) (M := B) (f := Int.castRingHom ℝ))

/-- In the completed integral basis Z = [U P], the stacked matrix F = [Uᵀ; E]
is block triangular after multiplication by Z. Writing FFᵀ in terms of FZ
reduces the desired inequality to positivity of two integer factors. -/
theorem gram_compare_of_inverse {r n s : ℕ} (E : Matrix (Fin r) (Fin n) ℤ)
    (U : Matrix (Fin n) (Fin s) ℤ) (P : Matrix (Fin n) (Fin r) ℤ)
    (hker : E * U = 0) (hne : (E * P).det ≠ 0)
    (hV : ∃ V : Matrix (Fin s ⊕ Fin r) (Fin n) ℤ,
      V * Matrix.fromCols U P = 1 ∧ Matrix.fromCols U P * V = 1) :
    0 < ((U.map Int.cast)ᵀ * U.map Int.cast : Matrix _ _ ℝ).det ∧
      ((U.map Int.cast)ᵀ * U.map Int.cast : Matrix _ _ ℝ).det ≤
      (E.map Int.cast * (E.map Int.cast)ᵀ : Matrix _ _ ℝ).det := by
  obtain ⟨V, hleft, hright⟩ := hV
  let Z := fromCols U P
  let F := fromRows Uᵀ E
  have hU : V.toRows₁ * U = 1 := by
    ext i j
    have h := congrArg (fun A => A (Sum.inl i) (Sum.inl j)) hleft
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hp := gram_pos_of_left_inverse U V.toRows₁ hU
  have hv : 0 < (V * Vᵀ).det := by
    have h : Zᵀ * Vᵀ = 1 := by rw [← transpose_mul, show V * Z = 1 from hleft, transpose_one]
    simpa only [transpose_transpose] using gram_pos_of_left_inverse Vᵀ Zᵀ h
  have hFZ : (F * Z).det = (Uᵀ * U).det * (E * P).det := by
    unfold F Z
    rw [fromRows_mul_fromCols, hker, det_fromBlocks_zero₂₁]
  have hFF : (F * Fᵀ).det = (Uᵀ * U).det * (E * Eᵀ).det := by
    unfold F
    rw [transpose_fromRows, transpose_transpose, fromRows_mul_fromCols,
      hker, det_fromBlocks_zero₂₁]
  have hprod : F * Fᵀ = (F * Z) * (V * Vᵀ) * (F * Z)ᵀ := by
    rw [← Matrix.mul_assoc, Matrix.mul_assoc F Z, show Z * V = 1 from hright,
      Matrix.mul_one, Matrix.mul_assoc, ← transpose_mul, Matrix.mul_assoc F Z,
      show Z * V = 1 from hright, Matrix.mul_one]
  have hdet := congrArg Matrix.det hprod
  rw [hFF, det_mul, det_mul, det_transpose, hFZ] at hdet
  have heq : (E * Eᵀ).det = (Uᵀ * U).det * ((E * P).det ^ 2 * (V * Vᵀ).det) := by
    apply mul_left_cancel₀ hp.ne'
    rw [hdet]
    ring
  have hle : (Uᵀ * U).det ≤ (E * Eᵀ).det := by
    rw [heq]
    exact le_mul_of_one_le_right hp.le (Int.add_one_le_of_lt (mul_pos (sq_pos_of_ne_zero hne) hv))
  rw [← transpose_map, ← transpose_map, ← cast_det_product, ← cast_det_product]
  exact ⟨Int.cast_pos.mpr hp, Int.cast_le.mpr hle⟩

end Sigma5

end Covolume

section ChartMatrix

/-! Recover the arithmetic kernel chart from an integral completion and
real row-span data. The input rows can contain duplicates and zero rows. -/

namespace Sigma5

theorem real_kernel {n r s : ℕ} (E : Matrix (Fin r) (Fin n) ℤ)
    (U : Matrix (Fin n) (Fin s) ℤ) (h : E * U = 0) :
    (E.map Int.cast : Matrix (Fin r) (Fin n) ℝ) *
      (U.map Int.cast : Matrix (Fin n) (Fin s) ℝ) = 0 := by
  ext i k
  have hk := congrArg (fun A => A i k) h
  simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply] at hk ⊢
  exact_mod_cast hk

theorem chart_of_inverse {n p q m r s : ℕ} (data : Data n p q)
    (B : Matrix (Fin m) (Fin n) ℤ)
    (covered : ∀ j, (∀ i, data.B j i = 0) ∨ ∃ h, ∀ i, data.B j i = B h i)
    (E : Matrix (Fin r) (Fin n) ℤ) (U : Matrix (Fin n) (Fin s) ℤ)
    (P : Matrix (Fin n) (Fin r) ℤ) (hker : E * U = 0)
    (hV : ∃ V : Matrix (Fin s ⊕ Fin r) (Fin n) ℤ,
      V * Matrix.fromCols U P = 1 ∧ Matrix.fromCols U P * V = 1)
    (hspan : ∃ C : Matrix (Fin m) (Fin r) ℝ, B.map Int.cast = C * E.map Int.cast) :
    ∃ chart : Chart data s, ∀ i k, chart.U i k = U i k := by
  obtain ⟨V, hleft, _⟩ := hV
  obtain ⟨C, hC⟩ := hspan
  have hB : (B.map Int.cast : Matrix (Fin m) (Fin n) ℝ) *
      (U.map Int.cast : Matrix (Fin n) (Fin s) ℝ) = 0 := by
    rw [hC, Matrix.mul_assoc, real_kernel E U hker, Matrix.mul_zero]
  refine ⟨⟨U, fun k i => (V (Sum.inl k) i : ℚ), ?_, ?_⟩, fun _ _ => rfl⟩
  · intro k l
    have h := congrArg (fun A => A (Sum.inl k) (Sum.inl l)) hleft
    simp [Matrix.mul_apply, Matrix.one_apply] at h
    exact_mod_cast h
  · intro j k
    rcases covered j with hz | ⟨h, heq⟩
    · simp [hz]
    simp_rw [heq]
    have hh := congrArg (fun A => A h k) hB
    simp only [Matrix.mul_apply, Matrix.map_apply, Matrix.zero_apply] at hh
    exact_mod_cast hh

end Sigma5

end ChartMatrix

section Spectral

/-! A diagonal compression admits a log-determinant lower bound with the
diagonal of the projection as coefficients. The proof diagonalizes the
compression and applies scalar Jensen to each rotated column. -/

namespace Sigma5

open Finset Matrix

private theorem log_weighted_mean {n : ℕ} (p w : Fin n → ℝ) (R : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (hw : ∀ i, 0 < w i)
    (hmean : (∑ i, p i * w i) = R) :
    0 < R ∧ (∑ i, p i * Real.log (w i)) ≤ Real.log R := by
  have hR : 0 < R := by
    obtain ⟨i, hi, hne⟩ := exists_ne_zero_of_sum_ne_zero (hs.trans_ne one_ne_zero)
    rw [← hmean]
    exact sum_pos' (fun k _ => mul_nonneg (hp k) (hw k).le)
      ⟨i, hi, mul_pos ((hp i).lt_of_ne hne.symm) (hw i)⟩
  refine ⟨hR, ?_⟩
  have h : (∑ i, p i * (Real.log (w i) - Real.log R)) ≤
      ∑ i, p i * (w i / R - 1) := by
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hp i)
    rw [← Real.log_div (hw i).ne' hR.ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hw i) hR)
  simp_rw [mul_sub, mul_one, ← mul_div_assoc, div_eq_mul_inv] at h
  rw [sum_sub_distrib, sum_sub_distrib, ← sum_mul, ← sum_mul, hs, one_mul, hmean,
    mul_inv_cancel₀ hR.ne', sub_self] at h
  exact sub_nonpos.mp h

theorem compressed_log {n r : ℕ} (X : Matrix (Fin n) (Fin r) ℝ) (w : Fin n → ℝ)
    (hw : ∀ i, 0 < w i) (hx : Xᵀ * X = 1) :
    0 < (Xᵀ * Matrix.diagonal w * X).det ∧
      (∑ i, (∑ j, (X i j)^2) * Real.log (w i)) ≤
        Real.log ((Xᵀ * Matrix.diagonal w * X).det) := by
  have hA : (Xᵀ * diagonal w * X).IsHermitian := by
    rw [isHermitian_iff_isSymm]
    show (Xᵀ * diagonal w * X)ᵀ = _
    rw [transpose_mul, transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  let O : Matrix (Fin r) (Fin r) ℝ := hA.eigenvectorUnitary
  let Y := X * O
  have o1 : Oᵀ * O = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self hA.eigenvectorUnitary
  have o2 : O * Oᵀ = 1 := by
    rw [← conjTranspose_eq_transpose_of_trivial, ← star_eq_conjTranspose]
    exact Unitary.coe_mul_star_self hA.eigenvectorUnitary
  have diag : Yᵀ * diagonal w * Y = diagonal hA.eigenvalues := by
    have h := hA.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial, RCLike.ofReal_real_eq_id, Function.id_comp] at h
    change Oᵀ * (Xᵀ * diagonal w * X) * O = diagonal hA.eigenvalues at h
    unfold Y
    rw [transpose_mul, ← h]
    simp only [Matrix.mul_assoc]
  have col (j : Fin r) : ∑ i, (Y i j)^2 = 1 := by
    have h : Yᵀ * Y = 1 := by
      unfold Y
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ, hx, Matrix.one_mul, o1]
    simpa [Matrix.mul_apply, sq] using congrArg (fun M => M j j) h
  have row (i : Fin n) : ∑ j, (X i j)^2 = ∑ j, (Y i j)^2 := by
    have h : Y * Yᵀ = X * Xᵀ := by
      unfold Y
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc O, o2, Matrix.one_mul]
    simpa [Matrix.mul_apply, sq] using congrArg (fun M => M i i) h.symm
  have avg (j : Fin r) : ∑ i, (Y i j)^2 * w i = hA.eigenvalues j := by
    rw [← diagonal_apply_eq hA.eigenvalues j, ← diag, Matrix.mul_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_diagonal, transpose_apply, sq, mul_right_comm]
  have hlog (j : Fin r) := log_weighted_mean (fun i => (Y i j)^2) w (hA.eigenvalues j)
    (fun _ => sq_nonneg _) (col j) hw (avg j)
  simp only [hA.det_eq_prod_eigenvalues, RCLike.ofReal_real_eq_id, id_eq]
  refine ⟨prod_pos fun j _ => (hlog j).1, ?_⟩
  rw [Real.log_prod (fun j _ => (hlog j).1.ne')]
  simp_rw [row, sum_mul]
  rw [sum_comm]
  exact sum_le_sum fun j _ => (hlog j).2

end Sigma5

end Spectral

section Frame

namespace Sigma5

open Matrix
open scoped MatrixOrder

variable {n r s m : ℕ}

/-- Whiten a full rank family using its positive square root. -/
theorem whiten (M : Matrix (Fin n) (Fin s) ℝ) (h : 0 < (Mᵀ * M).det) :
    ∃ S : Matrix (Fin s) (Fin s) ℝ,
      (M * S)ᵀ * (M * S) = 1 ∧ S.det^2 * (Mᵀ * M).det = 1 := by
  let G := Mᵀ * M
  have pos : 0 ≤ G := by
    unfold G
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (posSemidef_conjTranspose_mul_self _).nonneg
  let T := CFC.sqrt G
  have sqr : T * T = G := CFC.sqrt_mul_sqrt_self G pos
  have sym : Tᵀ = T := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (CFC.sqrt_nonneg G).posSemidef.isHermitian
  have unit : IsUnit T.det := by
    change 0 < G.det at h
    rw [← sqr, det_mul] at h
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul h.ne')
  have eq : T⁻¹ᵀ * G * T⁻¹ = 1 := by
    rw [transpose_nonsing_inv, sym, ← sqr, ← Matrix.mul_assoc, nonsing_inv_mul _ unit,
        Matrix.one_mul, mul_nonsing_inv _ unit]
  refine ⟨T⁻¹, ?_, ?_⟩
  · rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᵀ, ← Matrix.mul_assoc]
    exact eq
  · have hdet := congrArg Matrix.det eq
    rw [det_mul, det_mul, det_transpose, det_one] at hdet
    rw [sq, mul_right_comm]
    exact hdet

end Sigma5

end Frame

section Projection

/-!
# Orthogonal projection identities and the leverage bound

Project a coordinate vector minus any linear combination of the constraint
rows onto the column space of the orthonormal matrix. Its projection is
independent of that combination, and the squared residual is nonnegative.
-/

namespace Sigma5

open Matrix

theorem orthogonal_sum {n s r : ℕ}
    (X : Matrix (Fin n) (Fin s) ℝ) (Y : Matrix (Fin n) (Fin r) ℝ)
    (hd : n = s + r) (hx : Xᵀ * X = 1) (hy : Yᵀ * Y = 1) (ho : Yᵀ * X = 0) :
    X * Xᵀ + Y * Yᵀ = 1 := by
  have hot : Xᵀ * Y = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero]
      using congrArg Matrix.transpose ho
  let e : Fin n ≃ Fin s ⊕ Fin r := (finCongr hd).trans finSumFinEquiv.symm
  rw [← Matrix.fromCols_mul_fromRows, Matrix.fromCols_mul_fromRows_eq_one_comm e,
    Matrix.fromRows_mul_fromCols, hx, hy, ho, hot, Matrix.fromBlocks_one]

noncomputable def leverage {n s : ℕ} (X : Matrix (Fin n) (Fin s) ℝ) (i : Fin n) :=
  ∑ j, (X i j) ^ 2

theorem leverage_trace {n s : ℕ} (X : Matrix (Fin n) (Fin s) ℝ)
    (hx : Xᵀ * X = 1) : (∑ i, leverage X i) = (s : ℝ) := by
  have hsum (j : Fin s) : ∑ i, (X i j) ^ 2 = 1 := by
    simpa [Matrix.mul_apply, sq] using congrArg (fun M => M j j) hx
  unfold leverage
  rw [Finset.sum_comm]
  simp [hsum]

theorem leverage_bound {n s m : ℕ}
    (X : Matrix (Fin n) (Fin s) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (hx : Xᵀ * X = 1) (hk : B * X = 0) (i : Fin n) (v : Fin m → ℝ) :
    leverage X i ≤ ∑ k, ((if i = k then (1 : ℝ) else 0) - ∑ j, v j * B j k) ^ 2 := by
  let u := Pi.single i (1 : ℝ) - v ᵥ* B
  let w := X *ᵥ X.row i
  have hu : u ᵥ* X = X.row i := by
    unfold u
    rw [Matrix.sub_vecMul, Matrix.single_one_vecMul,
      Matrix.vecMul_vecMul, hk, Matrix.vecMul_zero, sub_zero]
  have hw : w ᵥ* X = X.row i := by
    unfold w
    rw [Matrix.vecMul_mulVec, hx, Matrix.vecMul_one]
  have orth : (u - w) ⬝ᵥ w = 0 := by
    change (u - w) ⬝ᵥ X *ᵥ X.row i = 0
    rw [Matrix.dotProduct_mulVec, Matrix.sub_vecMul, hu, hw, sub_self, zero_dotProduct]
  have h : 0 ≤ (u - w) ⬝ᵥ (u - w) :=
    Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  rw [dotProduct_sub, orth, sub_zero, sub_dotProduct, dotProduct_comm w u] at h
  have hu' : u ⬝ᵥ w = X.row i ⬝ᵥ X.row i := by
    unfold w
    rw [Matrix.dotProduct_mulVec, hu]
  rw [hu'] at h
  simpa only [leverage, sq, dotProduct, u, Pi.sub_apply, Pi.single_apply, eq_comm,
    Matrix.vecMul, Matrix.row_apply] using sub_nonneg.mp h

end Sigma5

end Projection

section ProjectedLog

/-!
Compress the diagonal weights to the orthogonal complement of the kernel.
Whitening contributes the reciprocal Gram determinant to the compression,
while the diagonal coefficients are precisely the complementary leverages.
-/

namespace Sigma5

open Matrix

theorem projected_log {n s r : ℕ} (X : Matrix (Fin n) (Fin s) ℝ)
    (E : Matrix (Fin r) (Fin n) ℝ) (w : Fin n → ℝ) (D : ℝ)
    (hd : n = s + r) (hx : Xᵀ * X = 1) (hker : E * X = 0)
    (hw : ∀ i, 0 < w i) (hg : 0 < (E * Eᵀ).det)
    (hdet : (E * Matrix.diagonal w * Eᵀ).det ≤ D) :
    (∑ i, (1 - leverage X i) * Real.log (w i)) ≤ Real.log (D / (E * Eᵀ).det) := by
  obtain ⟨S, hy, hs⟩ := whiten Eᵀ (by rwa [Matrix.transpose_transpose])
  rw [Matrix.transpose_transpose] at hs
  let Y := Eᵀ * S
  have ho : Yᵀ * X = 0 := by
    unfold Y
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      hker, Matrix.mul_zero]
  have hsum := orthogonal_sum X Y hd hx hy ho
  have coeff (i : Fin n) : 1 - leverage X i = ∑ j, (Y i j) ^ 2 := by
    rw [sub_eq_iff_eq_add, add_comm]
    simpa [leverage, Matrix.mul_apply, sq] using congrArg (fun M => M i i) hsum.symm
  have ratio : (Yᵀ * diagonal w * Y).det * (E * Eᵀ).det = (E * diagonal w * Eᵀ).det := by
    have hmat : Yᵀ * diagonal w * Y = Sᵀ * (E * diagonal w * Eᵀ) * S := by
      unfold Y
      simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hmat, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      mul_comm S.det _, mul_assoc (E * diagonal w * Eᵀ).det,
      mul_assoc (E * diagonal w * Eᵀ).det, ← sq, hs, mul_one]
  obtain ⟨hpos, hlog⟩ := compressed_log Y w hw hy
  simp_rw [coeff]
  exact hlog.trans (Real.log_le_log hpos ((le_div_iff₀ hg).mpr (ratio.trans_le hdet)))

end Sigma5

end ProjectedLog

section Scaled

/-!
The column residual bounds place each leverage inside its assigned bin.
Both the Gaussian loss and the local logarithmic estimate scale by the
ratio of the actual leverage to the upper endpoint of that bin.
-/

open Matrix

namespace Sigma5

theorem Bins.scaled {b : ℕ} (T : Bins b) (j : Fin b) (x : ℝ)
    (h0 : 0 ≤ x) (h1 : x ≤ T.L j) :
    ScalarBound (T.c j) (T.r j) (T.a ^ 2 * x) (x / T.L j * T.loss j) ∧
    2 * (x / T.L j * T.loss j) ≤ x *
      (1 + 2 * Real.log T.a - Real.log 4 - 2 * Real.log normConst -
        Real.log ((T.u j : ℝ) / 65536)) := by
  have hθ := div_nonneg h0 (T.hL j).le
  have hscale := (T.cost j).scale (T.hc j) (T.hr j)
    (mul_nonneg (sq_nonneg _) (T.hL j).le) hθ ((div_le_one (T.hL j)).mpr h1)
  rw [mul_left_comm (x / T.L j) (T.a ^ 2), div_mul_cancel₀ _ (T.hL j).ne'] at hscale
  have hcost := mul_le_mul_of_nonneg_left (T.scalar j) hθ
  rw [mul_left_comm (x / T.L j) 2, ← mul_assoc (x / T.L j) (T.L j),
    div_mul_cancel₀ _ (T.hL j).ne'] at hcost
  exact ⟨hscale, hcost⟩

theorem SparseInput.col_bound {n p q m b s : ℕ} (I : SparseInput n p q m b)
    (X : Matrix (Fin n) (Fin s) ℝ) (hx : Xᵀ * X = 1)
    (hk : (I.B.map Int.cast : Matrix (Fin m) (Fin n) ℝ) * X = 0)
    (i : Fin n) : leverage X i ≤ I.tab.L (I.bin i) := by
  obtain ⟨v, hv⟩ := I.col i
  exact (leverage_bound X _ hx hk i v).trans hv

end Sigma5

end Scaled

section Slice

/-!
Slice mass by Tonelli and translation invariance. The auxiliary window integrates
over a fixed interval in the direction of `v`, so the section need not carry a
separate choice of Lebesgue measure. All integrals are nonnegative.
-/

open MeasureTheory
open scoped ENNReal

namespace Sigma5

noncomputable def window (t : ℝ) : ℝ≥0∞ := if |t| < 1 then 1 else 0

@[fun_prop] theorem measurable_window : Measurable window := by
  exact Measurable.ite (measurableSet_lt (by fun_prop) measurable_const)
    measurable_const measurable_const

theorem lintegral_window : (∫⁻ t, window t) = 2 := by
  have hw : window = (Set.Ioo (-1 : ℝ) 1).indicator (1 : ℝ → ℝ≥0∞) := by
    ext t
    simp [window, Set.indicator, abs_lt]
  rw [hw, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]
  norm_num

variable {n : ℕ}

noncomputable def slice (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (v : Fin n → ℝ)
    (F : (Fin n → ℝ) → ℝ≥0∞) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, F (x + (t - L x) • v) * window (L x)

theorem measurable_slice (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (v : Fin n → ℝ)
    (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F) :
    Measurable (slice L v F) := by
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  unfold slice
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  fun_prop

theorem lintegral_slice (L : (Fin n → ℝ) →ₗ[ℝ] ℝ) (v : Fin n → ℝ)
    (hv : L v = 1) (F : (Fin n → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ t, f t * slice L v F t) = (∫⁻ t, window t) * ∫⁻ x, f (L x) * F x := by
  have hL : Measurable L := L.continuous_of_finiteDimensional.measurable
  let g := fun x => f (L x) * F x
  have hg : Measurable g := (hf.comp hL).mul hF
  calc
    _ = ∫⁻ t, ∫⁻ x, (f t * F (x + (t - L x) • v)) * window (L x) := by
      apply lintegral_congr
      intro t
      simp only [slice, mul_assoc]
      exact (lintegral_const_mul (f t) (by fun_prop)).symm
    _ = ∫⁻ x, ∫⁻ t, (f t * F (x + (t - L x) • v)) * window (L x) := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      unfold Function.uncurry
      fun_prop
    _ = ∫⁻ x, ∫⁻ a : ℝ, g (x + a • v) * window (L x) := by
      apply lintegral_congr
      intro x
      refine (lintegral_add_right_eq_self _ (L x)).symm.trans ?_
      apply lintegral_congr
      intro a
      simp only [g, add_sub_cancel_right, map_add, map_smul, hv, smul_eq_mul, mul_one,
        add_comm (L x) a]
    _ = ∫⁻ a : ℝ, ∫⁻ x, g (x + a • v) * window (L x) := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      unfold Function.uncurry
      fun_prop
    _ = ∫⁻ a : ℝ, ∫⁻ y, g y * window (L y - a) := by
      apply lintegral_congr
      intro a
      refine (lintegral_sub_right_eq_self _ (a • v)).symm.trans ?_
      apply lintegral_congr
      intro y
      simp only [sub_add_cancel, map_sub, map_smul, hv, smul_eq_mul, mul_one]
    _ = ∫⁻ y, ∫⁻ a : ℝ, g y * window (L y - a) := by
      apply lintegral_lintegral_swap
      apply Measurable.aemeasurable
      unfold Function.uncurry
      fun_prop
    _ = ∫⁻ y, g y * (∫⁻ a, window a) := by
      apply lintegral_congr
      intro y
      have hsym : ∀ a, window (L y - a) = window (a - L y) := by
        intro a
        unfold window
        rw [abs_sub_comm]
      simp_rw [hsym]
      rw [lintegral_const_mul (g y) (by fun_prop), lintegral_sub_right_eq_self window]
    _ = _ := by
      rw [lintegral_mul_const _ hg, mul_comm]

end Sigma5

end Slice

section Dominance

/-!
# One-dimensional dominance for the central interval

An even log-concave weight is decreasing with distance from the origin. Against
such a weight, the interval indicator dominates any density bounded by one with
at most the mass of the interval. The proof also handles infinite weights.
-/

namespace Sigma5

open MeasureTheory
open scoped ENNReal

/-- Symmetry and log-concavity imply radial monotonicity, including zero
and infinite values, by writing the inner point between the outer endpoints. -/
theorem mono_abs_of_even_logconcave (g : ℝ → ℝ≥0∞)
    (hlog : ∀ a : ℝ, 0 < a → a < 1 → ∀ t u : ℝ,
      (g t)^(1-a) * (g u)^a ≤ g ((1-a)*t+a*u))
    (heven : ∀ t, g (-t) = g t) : ∀ t u : ℝ, |t| ≤ |u| → g u ≤ g t := by
  intro t u h
  rcases h.eq_or_lt with heq | hlt
  · rcases abs_eq_abs.mp heq with htu | htu <;> simp [htu, heven]
  have hu : 0 < |u| := (abs_nonneg _).trans_lt hlt
  have hratio : |t / u| < 1 := by
    rw [abs_div, div_lt_one hu]
    exact hlt
  obtain ⟨hl, hr⟩ := abs_lt.mp hratio
  let a := (1 - t/u)/2
  have ha : 0 < a := by unfold a; linarith
  have hb : a < 1 := by unfold a; linarith
  have htu : (1-a)*u+a*(-u) = t := by
    have hne := abs_pos.mp hu
    unfold a
    field_simp
    ring
  have hmean := hlog a ha hb u (-u)
  rw [heven, ← ENNReal.rpow_add_of_nonneg (1-a) a (sub_nonneg.mpr hb.le) ha.le,
    sub_add_cancel, ENNReal.rpow_one, htu] at hmean
  exact hmean

private theorem unit_interval_mass (w : ℝ → ℝ≥0∞)
    (hw : ∀ t, w t = if |t| < 1 then 1 else 0) :
    (∫⁻ t, w t) = ENNReal.ofReal (1 - (-1 : ℝ)) := by
  have heq : w = (Set.Ioo (-1 : ℝ) 1).indicator 1 := by
    funext t
    simp [hw, abs_lt, Set.indicator]
  rw [heq, lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo]

/-- Compare a bounded density with the unit-radius interval. Use a pointwise
transfer inequality with threshold g(1), avoiding subtraction in ℝ≥0∞. -/
theorem lintegral_center_dominance (f w g : ℝ → ℝ≥0∞)
    (fm : Measurable f) (wm : Measurable w) (gm : Measurable g)
    (hw : ∀ t, w t = if |t| < 1 then 1 else 0) (hf1 : ∀ t, f t ≤ 1)
    (hf : (∫⁻ t, f t) ≤ (∫⁻ t, w t))
    (hmono : ∀ t u : ℝ, |t| ≤ |u| → g u ≤ g t) :
    (∫⁻ t, f t * g t) ≤ (∫⁻ t, w t * g t) := by
  have hinner (t : ℝ) (ht : |t| < 1) : g 1 ≤ g t :=
    hmono t 1 (by simpa using ht.le)
  by_cases hc : g 1 = ⊤
  · have htop : (∫⁻ t, w t * g 1) ≤ ∫⁻ t, w t * g t := by
      refine lintegral_mono fun t => ?_
      by_cases h : |t| < 1
      · exact mul_le_mul_right (hinner t h) _
      · simp [hw, h]
    have hn : (∫⁻ t, w t) ≠ 0 := by
      rw [unit_interval_mass w hw, ENNReal.ofReal_ne_zero_iff]
      norm_num
    rw [lintegral_mul_const _ wm, hc, ENNReal.mul_top hn] at htop
    exact le_top.trans htop
  have haux (t : ℝ) :
      f t * g t + w t * g 1 ≤ w t * g t + f t * g 1 := by
    by_cases ht : |t| < 1
    · rw [hw, ite_eq_left_iff.mpr (fun h => (h ht).elim), one_mul, one_mul]
      obtain ⟨d, hd⟩ := exists_add_of_le (hinner t ht)
      have hfd : f t * d ≤ d := by
        simpa using mul_le_mul_left (hf1 t) d
      calc
        _ = (f t * g 1 + f t * d) + g 1 := by rw [hd, mul_add]
        _ ≤ (f t * g 1 + d) + g 1 := by gcongr
        _ = _ := by rw [hd]; ac_rfl
    · have hu := hmono 1 t (by simpa using le_of_not_gt ht)
      simpa [hw, ht] using mul_le_mul_right hu (f t)
  have hsum := lintegral_mono (μ := volume) haux
  rw [lintegral_add_left (f := fun t => f t * g t) (fm.mul gm),
    lintegral_add_left (f := fun t => w t * g t) (wm.mul gm),
    lintegral_mul_const _ wm, lintegral_mul_const _ fm] at hsum
  have hfin : (∫⁻ t, w t) * g 1 ≠ ⊤ :=
    ENNReal.mul_ne_top (by rw [unit_interval_mass w hw]; exact ENNReal.ofReal_ne_top) hc
  apply ENNReal.le_of_add_le_add_right hfin
  exact hsum.trans (add_le_add le_rfl (mul_le_mul_left hf _))

end Sigma5

end Dominance

section Prekopa

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

The license for this section is reproduced in THIRD_PARTY_LICENSE.

Modified locally for Lean 4.34.1: keep the Fin n version, export it,
remove module header. Adapted from the following file.
https://github.com/Deicyde/atlas-lean/blob/6d86aab7c69a0732e0ad29311296212110873806/MathlibExt/MeasureTheory/Integral/PrekopaLeindler.lean
-/

section
open MeasureTheory

open scoped ENNReal

namespace MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted

-- Weighted AM–GM and superadditivity for `ℝ≥0∞`, and one-dimensional
-- Brunn–Minkowski for compact sets: building blocks for Prékopa–Leindler.

private theorem ennreal_geom_mean_le_arith_mean2
    (a b : ℝ≥0∞) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    a ^ (1 - t) * b ^ t ≤ ENNReal.ofReal (1 - t) * a + ENNReal.ofReal t * b := by
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have hpq : (1 / (1 - t)).HolderConjugate (1 / t) := by
    rw [Real.holderConjugate_iff]
    constructor
    · rw [lt_div_iff₀ h1t]; linarith
    · field_simp; ring
  have hY := ENNReal.young_inequality (a ^ (1 - t)) (b ^ t) hpq
  have e1 : ((a ^ (1 - t)) ^ (1 / (1 - t)) : ℝ≥0∞) = a := by
    rw [← ENNReal.rpow_mul]
    have : (1 - t) * (1 / (1 - t)) = 1 := by field_simp
    rw [this, ENNReal.rpow_one]
  have e2 : ((b ^ t) ^ (1 / t) : ℝ≥0∞) = b := by
    rw [← ENNReal.rpow_mul]
    have : t * (1 / t) = 1 := by field_simp
    rw [this, ENNReal.rpow_one]
  rw [e1, e2] at hY
  have d1 : (a / ENNReal.ofReal (1 / (1 - t)) : ℝ≥0∞) = ENNReal.ofReal (1 - t) * a := by
    have : ENNReal.ofReal (1 / (1 - t)) = (ENNReal.ofReal (1 - t))⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos h1t]
    rw [this, div_eq_mul_inv, inv_inv, mul_comm]
  have d2 : (b / ENNReal.ofReal (1 / t) : ℝ≥0∞) = ENNReal.ofReal t * b := by
    have : ENNReal.ofReal (1 / t) = (ENNReal.ofReal t)⁻¹ := by
      rw [one_div, ENNReal.ofReal_inv_of_pos ht0]
    rw [this, div_eq_mul_inv, inv_inv, mul_comm]
  rw [d1, d2] at hY
  exact hY

private theorem ennreal_add_rpow_mul_le {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (u₁ u₂ v₁ v₂ : ℝ≥0∞) :
    u₁ ^ (1 - t) * v₁ ^ t + u₂ ^ (1 - t) * v₂ ^ t ≤
      (u₁ + u₂) ^ (1 - t) * (v₁ + v₂) ^ t := by
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have h1t' : (0 : ℝ) ≤ 1 - t := le_of_lt h1t
  have ht0' : (0 : ℝ) ≤ t := le_of_lt ht0
  have hz1 : (0 : ℝ≥0∞) ^ (1 - t) = 0 := ENNReal.zero_rpow_of_pos h1t
  have hzt : (0 : ℝ≥0∞) ^ t = 0 := ENNReal.zero_rpow_of_pos ht0
  by_cases hA0 : u₁ + u₂ = 0
  · have hu1 : u₁ = 0 := by
      have hle : u₁ ≤ u₁ + u₂ := le_add_of_nonneg_right (by positivity)
      rw [hA0] at hle
      exact le_antisymm hle (by positivity)
    have hu2 : u₂ = 0 := by
      have hle : u₂ ≤ u₁ + u₂ := le_add_of_nonneg_left (by positivity)
      rw [hA0] at hle
      exact le_antisymm hle (by positivity)
    simp [hu1, hu2, hz1]
  by_cases hB0 : v₁ + v₂ = 0
  · have hv1 : v₁ = 0 := by
      have hle : v₁ ≤ v₁ + v₂ := le_add_of_nonneg_right (by positivity)
      rw [hB0] at hle
      exact le_antisymm hle (by positivity)
    have hv2 : v₂ = 0 := by
      have hle : v₂ ≤ v₁ + v₂ := le_add_of_nonneg_left (by positivity)
      rw [hB0] at hle
      exact le_antisymm hle (by positivity)
    simp [hv1, hv2, hzt]
  by_cases hAT : u₁ + u₂ = ⊤
  · have hBt : (v₁ + v₂) ^ t ≠ 0 := by
      intro hcon
      rcases ENNReal.rpow_eq_zero_iff.mp hcon with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hB0 h1
      · linarith
    have hRHS : (u₁ + u₂) ^ (1 - t) * (v₁ + v₂) ^ t = ⊤ := by
      rw [hAT, ENNReal.top_rpow_of_pos h1t, ENNReal.top_mul hBt]
    rw [hRHS]
    exact le_top
  by_cases hBT : v₁ + v₂ = ⊤
  · have hAt : (u₁ + u₂) ^ (1 - t) ≠ 0 := by
      intro hcon
      rcases ENNReal.rpow_eq_zero_iff.mp hcon with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact hA0 h1
      · linarith
    have hRHS : (u₁ + u₂) ^ (1 - t) * (v₁ + v₂) ^ t = ⊤ := by
      rw [hBT, ENNReal.top_rpow_of_pos ht0, mul_comm]
      exact ENNReal.top_mul hAt
    rw [hRHS]
    exact le_top
  have hAne : (u₁ + u₂) ≠ ⊤ := hAT
  have hBne : (v₁ + v₂) ≠ ⊤ := hBT
  have hAinv : (u₁ + u₂) * (u₁ + u₂)⁻¹ = 1 := ENNReal.mul_inv_cancel hA0 hAne
  have hBinv : (v₁ + v₂) * (v₁ + v₂)⁻¹ = 1 := ENNReal.mul_inv_cancel hB0 hBne
  have hU : u₁ * (u₁ + u₂)⁻¹ + u₂ * (u₁ + u₂)⁻¹ = 1 := by
    rw [← add_mul, hAinv]
  have hV : v₁ * (v₁ + v₂)⁻¹ + v₂ * (v₁ + v₂)⁻¹ = 1 := by
    rw [← add_mul, hBinv]
  have hAu1 : (u₁ + u₂) * (u₁ * (u₁ + u₂)⁻¹) = u₁ := by
    calc (u₁ + u₂) * (u₁ * (u₁ + u₂)⁻¹)
        = ((u₁ + u₂) * (u₁ + u₂)⁻¹) * u₁ := by ring
      _ = u₁ := by rw [hAinv, one_mul]
  have hAu2 : (u₁ + u₂) * (u₂ * (u₁ + u₂)⁻¹) = u₂ := by
    calc (u₁ + u₂) * (u₂ * (u₁ + u₂)⁻¹)
        = ((u₁ + u₂) * (u₁ + u₂)⁻¹) * u₂ := by ring
      _ = u₂ := by rw [hAinv, one_mul]
  have hBv1 : (v₁ + v₂) * (v₁ * (v₁ + v₂)⁻¹) = v₁ := by
    calc (v₁ + v₂) * (v₁ * (v₁ + v₂)⁻¹)
        = ((v₁ + v₂) * (v₁ + v₂)⁻¹) * v₁ := by ring
      _ = v₁ := by rw [hBinv, one_mul]
  have hBv2 : (v₁ + v₂) * (v₂ * (v₁ + v₂)⁻¹) = v₂ := by
    calc (v₁ + v₂) * (v₂ * (v₁ + v₂)⁻¹)
        = ((v₁ + v₂) * (v₁ + v₂)⁻¹) * v₂ := by ring
      _ = v₂ := by rw [hBinv, one_mul]
  have e1 : u₁ ^ (1 - t) = (u₁ + u₂) ^ (1 - t) * (u₁ * (u₁ + u₂)⁻¹) ^ (1 - t) := by
    conv_lhs => rw [← hAu1]
    rw [ENNReal.mul_rpow_of_nonneg _ _ h1t']
  have e2 : u₂ ^ (1 - t) = (u₁ + u₂) ^ (1 - t) * (u₂ * (u₁ + u₂)⁻¹) ^ (1 - t) := by
    conv_lhs => rw [← hAu2]
    rw [ENNReal.mul_rpow_of_nonneg _ _ h1t']
  have e3 : v₁ ^ t = (v₁ + v₂) ^ t * (v₁ * (v₁ + v₂)⁻¹) ^ t := by
    conv_lhs => rw [← hBv1]
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht0']
  have e4 : v₂ ^ t = (v₁ + v₂) ^ t * (v₂ * (v₁ + v₂)⁻¹) ^ t := by
    conv_lhs => rw [← hBv2]
    rw [ENNReal.mul_rpow_of_nonneg _ _ ht0']
  have g1 := ennreal_geom_mean_le_arith_mean2 (u₁ * (u₁ + u₂)⁻¹) (v₁ * (v₁ + v₂)⁻¹)
    ht0 ht1
  have g2 := ennreal_geom_mean_le_arith_mean2 (u₂ * (u₁ + u₂)⁻¹) (v₂ * (v₁ + v₂)⁻¹)
    ht0 ht1
  have hS : (u₁ * (u₁ + u₂)⁻¹) ^ (1 - t) * (v₁ * (v₁ + v₂)⁻¹) ^ t +
        (u₂ * (u₁ + u₂)⁻¹) ^ (1 - t) * (v₂ * (v₁ + v₂)⁻¹) ^ t ≤ 1 := by
    calc (u₁ * (u₁ + u₂)⁻¹) ^ (1 - t) * (v₁ * (v₁ + v₂)⁻¹) ^ t +
          (u₂ * (u₁ + u₂)⁻¹) ^ (1 - t) * (v₂ * (v₁ + v₂)⁻¹) ^ t
        ≤ (ENNReal.ofReal (1 - t) * (u₁ * (u₁ + u₂)⁻¹) +
            ENNReal.ofReal t * (v₁ * (v₁ + v₂)⁻¹)) +
          (ENNReal.ofReal (1 - t) * (u₂ * (u₁ + u₂)⁻¹) +
            ENNReal.ofReal t * (v₂ * (v₁ + v₂)⁻¹)) :=
          add_le_add g1 g2
      _ = ENNReal.ofReal (1 - t) * (u₁ * (u₁ + u₂)⁻¹ + u₂ * (u₁ + u₂)⁻¹) +
          ENNReal.ofReal t * (v₁ * (v₁ + v₂)⁻¹ + v₂ * (v₁ + v₂)⁻¹) := by ring
      _ = 1 := by
          rw [hU, hV, mul_one, mul_one, ← ENNReal.ofReal_add h1t' ht0']
          have hring : (1 - t) + t = 1 := by ring
          rw [hring, ENNReal.ofReal_one]
  calc u₁ ^ (1 - t) * v₁ ^ t + u₂ ^ (1 - t) * v₂ ^ t
      = (u₁ + u₂) ^ (1 - t) * (v₁ + v₂) ^ t *
        ((u₁ * (u₁ + u₂)⁻¹) ^ (1 - t) * (v₁ * (v₁ + v₂)⁻¹) ^ t +
          (u₂ * (u₁ + u₂)⁻¹) ^ (1 - t) * (v₂ * (v₁ + v₂)⁻¹) ^ t) := by
        rw [e1, e2, e3, e4]; ring
    _ ≤ (u₁ + u₂) ^ (1 - t) * (v₁ + v₂) ^ t * 1 :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (u₁ + u₂) ^ (1 - t) * (v₁ + v₂) ^ t := mul_one _

open scoped Pointwise in
private theorem compact_add_volume_le_1d {K L : Set ℝ}
    (hK : IsCompact K) (hL : IsCompact L)
    (hKne : K.Nonempty) (hLne : L.Nonempty) :
    volume K + volume L ≤ volume (K + L) := by
  obtain ⟨a₁, ha₁K, ha₁⟩ := hK.exists_isMaxOn hKne continuousOn_id
  obtain ⟨b₀, hb₀L, hb₀⟩ := hL.exists_isMinOn hLne continuousOn_id
  have hAcomp : IsCompact ((fun x => x + b₀) '' K) :=
    hK.image (continuous_id.add continuous_const)
  have hBcomp : IsCompact ((fun y => a₁ + y) '' L) :=
    hL.image (continuous_const.add continuous_id)
  have hAmeas : MeasurableSet ((fun x => x + b₀) '' K) := hAcomp.measurableSet
  have hBmeas : MeasurableSet ((fun y => a₁ + y) '' L) := hBcomp.measurableSet
  have hAK : (fun x => x + b₀) '' K = (fun x => x + (-b₀)) ⁻¹' K := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hyK, rfl⟩
      have hring : (y + b₀) + (-b₀) = y := by ring
      rw [hring]
      exact hyK
    · intro hx
      refine ⟨x + (-b₀), hx, by ring⟩
  have hBK : (fun y => a₁ + y) '' L = (fun y => (-a₁) + y) ⁻¹' L := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨z, hzL, rfl⟩
      have hring : (-a₁) + (a₁ + z) = z := by ring
      rw [hring]
      exact hzL
    · intro hy
      refine ⟨(-a₁) + y, hy, by ring⟩
  have hvolA : volume ((fun x => x + b₀) '' K) = volume K := by
    rw [hAK]
    exact (measurePreserving_add_right volume (-b₀)).measure_preimage_emb
      (measurableEmbedding_addRight (-b₀)) K
  have hvolB : volume ((fun y => a₁ + y) '' L) = volume L := by
    rw [hBK]
    exact (measurePreserving_add_left volume (-a₁)).measure_preimage_emb
      (measurableEmbedding_addLeft (-a₁)) L
  have hAsub : (fun x => x + b₀) '' K ⊆ K + L := by
    rintro x ⟨y, hyK, rfl⟩
    exact Set.add_mem_add hyK hb₀L
  have hBsub : (fun y => a₁ + y) '' L ⊆ K + L := by
    rintro y ⟨z, hzL, rfl⟩
    exact Set.add_mem_add ha₁K hzL
  have hAlo : (fun x => x + b₀) '' K ⊆ Set.Iic (a₁ + b₀) := by
    rintro x ⟨y, hyK, rfl⟩
    simp only [Set.mem_Iic]
    have hle : y ≤ a₁ := ha₁ hyK
    linarith
  have hBhi : (fun y => a₁ + y) '' L ⊆ Set.Ici (a₁ + b₀) := by
    rintro y ⟨z, hzL, rfl⟩
    simp only [Set.mem_Ici]
    have hle : b₀ ≤ z := hb₀ hzL
    linarith
  have hIsub : (fun x => x + b₀) '' K ∩ (fun y => a₁ + y) '' L ⊆ {a₁ + b₀} := by
    rintro x ⟨hxA, hxB⟩
    simp only [Set.mem_singleton_iff]
    exact le_antisymm (hAlo hxA) (hBhi hxB)
  have hI : volume ((fun x => x + b₀) '' K ∩ (fun y => a₁ + y) '' L) = 0 := by
    refine le_antisymm ?_ (by positivity)
    calc volume ((fun x => x + b₀) '' K ∩ (fun y => a₁ + y) '' L)
          ≤ volume ({a₁ + b₀} : Set ℝ) := measure_mono hIsub
      _ = 0 := Real.volume_singleton
  have hdisj1 : Disjoint ((fun x => x + b₀) '' K \ (fun y => a₁ + y) '' L)
      ((fun x => x + b₀) '' K ∩ (fun y => a₁ + y) '' L) :=
    Set.disjoint_sdiff_inter
  have hdisj2 : Disjoint ((fun x => x + b₀) '' K \ (fun y => a₁ + y) '' L)
      ((fun y => a₁ + y) '' L) :=
    Set.disjoint_left.mpr fun x hxC hxB => hxC.2 hxB
  have hunion1 : (fun x => x + b₀) '' K \ (fun y => a₁ + y) '' L ∪
      (fun x => x + b₀) '' K ∩ (fun y => a₁ + y) '' L = (fun x => x + b₀) '' K :=
    Set.sdiff_union_inter _ _
  have hunion2 : (fun x => x + b₀) '' K \ (fun y => a₁ + y) '' L ∪
      (fun y => a₁ + y) '' L =
      (fun x => x + b₀) '' K ∪ (fun y => a₁ + y) '' L := by
    ext x
    simp only [Set.mem_union, Set.mem_sdiff]
    tauto
  have hvolA' : volume ((fun x => x + b₀) '' K)
      = volume ((fun x => x + b₀) '' K \ (fun y => a₁ + y) '' L)
        + volume ((fun x => x + b₀) '' K ∩ (fun y => a₁ + y) '' L) := by
    have h := measure_union (μ := volume) hdisj1 (hAmeas.inter hBmeas)
    rw [hunion1] at h
    exact h
  have hvolU : volume ((fun x => x + b₀) '' K ∪ (fun y => a₁ + y) '' L)
      = volume ((fun x => x + b₀) '' K \ (fun y => a₁ + y) '' L)
        + volume ((fun y => a₁ + y) '' L) := by
    have h := measure_union (μ := volume) hdisj2 hBmeas
    rw [hunion2] at h
    exact h
  calc volume K + volume L
      = volume ((fun x => x + b₀) '' K \ (fun y => a₁ + y) '' L)
        + volume ((fun y => a₁ + y) '' L) := by
        rw [← hvolA, ← hvolB, hvolA', hI, add_zero]
    _ = volume ((fun x => x + b₀) '' K ∪ (fun y => a₁ + y) '' L) := hvolU.symm
    _ ≤ volume (K + L) :=
        measure_mono (Set.union_subset hAsub hBsub)

private theorem volume_image_const_mul_of_nonneg (K : Set ℝ) {c : ℝ} (hc : 0 ≤ c) :
    volume ((fun x => c * x) '' K) = ENNReal.ofReal c * volume K := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · have hsub : (fun x => (0 : ℝ) * x) '' K ⊆ {0} := by
      rintro x ⟨y, _, rfl⟩
      simp
    have hvol : volume ((fun x => (0 : ℝ) * x) '' K) = 0 :=
      le_antisymm ((measure_mono hsub).trans (le_of_eq Real.volume_singleton))
        (by positivity)
    rw [hvol, ENNReal.ofReal_zero, zero_mul]
  · have hcne : c ≠ 0 := ne_of_gt hpos
    have him : (fun x => c * x) '' K = (fun x => c⁻¹ * x) ⁻¹' K := by
      ext x
      simp only [Set.mem_image, Set.mem_preimage]
      constructor
      · rintro ⟨y, hyK, hyx⟩
        rw [← hyx, inv_mul_cancel_left₀ hcne y]
        exact hyK
      · intro hx
        exact ⟨c⁻¹ * x, hx, mul_inv_cancel_left₀ hcne x⟩
    rw [him, Real.volume_preimage_mul_left (inv_ne_zero hcne)]
    congr 1
    rw [inv_inv, abs_of_pos hpos]

open scoped Pointwise in
private theorem compact_brunn_minkowski_scaled {K L : Set ℝ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hK : IsCompact K) (hL : IsCompact L)
    (hKne : K.Nonempty) (hLne : L.Nonempty) :
    ENNReal.ofReal (1 - t) * volume K + ENNReal.ofReal t * volume L ≤
      volume ((fun x => (1 - t) * x) '' K + (fun y => t * y) '' L) := by
  have h1t : (0 : ℝ) ≤ 1 - t := by linarith
  have ht0' : (0 : ℝ) ≤ t := le_of_lt ht0
  have hK' : IsCompact ((fun x => (1 - t) * x) '' K) :=
    hK.image (continuous_const.mul continuous_id)
  have hL' : IsCompact ((fun y => t * y) '' L) :=
    hL.image (continuous_const.mul continuous_id)
  have hKne' : ((fun x => (1 - t) * x) '' K).Nonempty := hKne.image _
  have hLne' : ((fun y => t * y) '' L).Nonempty := hLne.image _
  have hbase := compact_add_volume_le_1d hK' hL' hKne' hLne'
  rw [volume_image_const_mul_of_nonneg K h1t,
    volume_image_const_mul_of_nonneg L ht0'] at hbase
  exact hbase

open scoped Pointwise in
private theorem compact_prekopa_indicator {K L : Set ℝ} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    (hK : IsCompact K) (hL : IsCompact L)
    (hKne : K.Nonempty) (hLne : L.Nonempty) :
    volume K ^ (1 - t) * volume L ^ t ≤
      volume ((fun x => (1 - t) * x) '' K + (fun y => t * y) '' L) := by
  refine le_trans (ennreal_geom_mean_le_arith_mean2 _ _ ht0 ht1) ?_
  exact compact_brunn_minkowski_scaled ht0 ht1 hK hL hKne hLne

private theorem volume_image_add_right (S : Set ℝ) (c : ℝ) :
    volume ((fun x => x + c) '' S) = volume S := by
  have h : (fun x => x + c) '' S = (fun x => x + (-c)) ⁻¹' S := by
    ext x
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨y, hyS, rfl⟩
      have hring : (y + c) + (-c) = y := by ring
      rw [hring]
      exact hyS
    · intro hx
      exact ⟨x + (-c), hx, by ring⟩
  rw [h]
  exact (measurePreserving_add_right volume (-c)).measure_preimage_emb
    (measurableEmbedding_addRight (-c)) S

private theorem volume_image_add_left (S : Set ℝ) (c : ℝ) :
    volume ((fun x => c + x) '' S) = volume S := by
  have h : (fun x => c + x) = (fun x => x + c) := by
    funext x
    exact add_comm c x
  rw [h]
  exact volume_image_add_right S c

private theorem volume_image_affine_add_right (S : Set ℝ) {a c : ℝ} (ha : 0 ≤ a) :
    volume ((fun x => a * x + c) '' S) = ENNReal.ofReal a * volume S := by
  have h : (fun x => a * x + c) '' S
      = (fun z => z + c) '' ((fun x => a * x) '' S) := by
    ext z
    simp only [Set.mem_image]
    constructor
    · rintro ⟨y, hyS, rfl⟩
      exact ⟨a * y, ⟨y, hyS, rfl⟩, rfl⟩
    · rintro ⟨w, ⟨y, hyS, rfl⟩, rfl⟩
      exact ⟨y, hyS, rfl⟩
  rw [h, volume_image_add_right, volume_image_const_mul_of_nonneg S ha]

private theorem volume_image_affine_add_left (S : Set ℝ) (c : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    volume ((fun x => c + a * x) '' S) = ENNReal.ofReal a * volume S := by
  have h : (fun x => c + a * x) = (fun x => a * x + c) := by
    funext x
    exact add_comm _ _
  rw [h]
  exact volume_image_affine_add_right S ha

private theorem exists_lt_add_lt {A B C t : ℝ}
    (hA : 0 < A) (hB : 0 < B)
    (hlt : C < (1 - t) * A + t * B) :
    ∃ r1 r2 : ℝ, 0 ≤ r1 ∧ r1 < A ∧ 0 ≤ r2 ∧ r2 < B ∧
      C < (1 - t) * r1 + t * r2 := by
  have hδpos : 0 < (1 - t) * A + t * B - C := by linarith
  set ε := min (A / 2) (min (B / 2) (((1 - t) * A + t * B - C) / 2)) with hεdef
  have hA2 : (0 : ℝ) < A / 2 := by linarith
  have hB2 : (0 : ℝ) < B / 2 := by linarith
  have hδ2 : (0 : ℝ) < ((1 - t) * A + t * B - C) / 2 := by linarith
  have hεpos : 0 < ε := by
    rw [hεdef]
    exact lt_min_iff.mpr ⟨hA2, lt_min_iff.mpr ⟨hB2, hδ2⟩⟩
  have hεA : ε ≤ A / 2 := by
    rw [hεdef]
    exact min_le_left _ _
  have hεB : ε ≤ B / 2 := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hεδ : ε ≤ ((1 - t) * A + t * B - C) / 2 := by
    rw [hεdef]
    exact (min_le_right _ _).trans (min_le_right _ _)
  have hεδlt : ε < (1 - t) * A + t * B - C := by
    have h2 : ((1 - t) * A + t * B - C) / 2 < (1 - t) * A + t * B - C := by
      linarith
    exact lt_of_le_of_lt hεδ h2
  refine ⟨A - ε, B - ε, by linarith, by linarith, by linarith, by linarith, ?_⟩
  have hring : (1 - t) * (A - ε) + t * (B - ε)
      = ((1 - t) * A + t * B) - ε := by ring
  rw [hring]
  linarith

open scoped Pointwise in
private theorem measurable_brunn_minkowski_scaled {A B : Set ℝ} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hAne : A.Nonempty) (hBne : B.Nonempty) :
    ENNReal.ofReal (1 - t) * volume A + ENNReal.ofReal t * volume B ≤
      volume ((fun x => (1 - t) * x) '' A + (fun y => t * y) '' B) := by
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have h1t' : (0 : ℝ) ≤ 1 - t := le_of_lt h1t
  have ht0' : (0 : ℝ) ≤ t := le_of_lt ht0
  have h1t_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - t) := by
    rw [ENNReal.ofReal_pos]
    exact h1t
  have ht_pos : (0 : ℝ≥0∞) < ENNReal.ofReal t := by
    rw [ENNReal.ofReal_pos]
    exact ht0
  have h1t_ne : ENNReal.ofReal (1 - t) ≠ 0 := ne_of_gt h1t_pos
  have ht_ne : ENNReal.ofReal t ≠ 0 := ne_of_gt ht_pos
  by_cases hAinf : volume A = ⊤
  · obtain ⟨b0, hb0⟩ := hBne
    have hsub : (fun x => (1 - t) * x + t * b0) '' A ⊆
        (fun x => (1 - t) * x) '' A + (fun y => t * y) '' B := by
      rintro z ⟨y, hyA, rfl⟩
      exact Set.add_mem_add ⟨y, hyA, rfl⟩ ⟨b0, hb0, rfl⟩
    have hvol : volume ((fun x => (1 - t) * x + t * b0) '' A) = ⊤ := by
      rw [volume_image_affine_add_right A h1t', hAinf]
      rw [mul_comm]
      exact ENNReal.top_mul h1t_ne
    have hle : (⊤ : ℝ≥0∞) ≤
        volume ((fun x => (1 - t) * x) '' A + (fun y => t * y) '' B) := by
      rw [← hvol]
      exact measure_mono hsub
    have hLHS : ENNReal.ofReal (1 - t) * volume A + ENNReal.ofReal t * volume B
        = ⊤ := by
      rw [hAinf, mul_comm (ENNReal.ofReal (1 - t)) ⊤, ENNReal.top_mul h1t_ne]
      simp
    rw [hLHS]
    exact hle
  · by_cases hBinf : volume B = ⊤
    · obtain ⟨a0, ha0⟩ := hAne
      have hsub : (fun y => (1 - t) * a0 + t * y) '' B ⊆
          (fun x => (1 - t) * x) '' A + (fun y => t * y) '' B := by
        rintro z ⟨y, hyB, rfl⟩
        exact Set.add_mem_add ⟨a0, ha0, rfl⟩ ⟨y, hyB, rfl⟩
      have hvol : volume ((fun y => (1 - t) * a0 + t * y) '' B) = ⊤ := by
        rw [volume_image_affine_add_left B _ ht0', hBinf]
        rw [mul_comm]
        exact ENNReal.top_mul ht_ne
      have hle : (⊤ : ℝ≥0∞) ≤
          volume ((fun x => (1 - t) * x) '' A + (fun y => t * y) '' B) := by
        rw [← hvol]
        exact measure_mono hsub
      have hLHS : ENNReal.ofReal (1 - t) * volume A + ENNReal.ofReal t * volume B
          = ⊤ := by
        rw [hBinf, mul_comm (ENNReal.ofReal t) ⊤, ENNReal.top_mul ht_ne]
        simp
      rw [hLHS]
      exact hle
    · have hAfin : volume A ≠ ⊤ := hAinf
      have hBfin : volume B ≠ ⊤ := hBinf
      by_cases hA0 : volume A = 0
      · by_cases hB0 : volume B = 0
        · have hLHS : ENNReal.ofReal (1 - t) * volume A
              + ENNReal.ofReal t * volume B = 0 := by
            rw [hA0, hB0, mul_zero, mul_zero, add_zero]
          rw [hLHS]
          exact zero_le
        · obtain ⟨a0, ha0⟩ := hAne
          have hsub : (fun y => (1 - t) * a0 + t * y) '' B ⊆
              (fun x => (1 - t) * x) '' A + (fun y => t * y) '' B := by
            rintro z ⟨y, hyB, rfl⟩
            exact Set.add_mem_add ⟨a0, ha0, rfl⟩ ⟨y, hyB, rfl⟩
          have hvol : volume ((fun y => (1 - t) * a0 + t * y) '' B)
              = ENNReal.ofReal t * volume B :=
            volume_image_affine_add_left B _ ht0'
          have hle : ENNReal.ofReal t * volume B ≤
              volume ((fun x => (1 - t) * x) '' A + (fun y => t * y) '' B) := by
            rw [← hvol]
            exact measure_mono hsub
          have hLHS : ENNReal.ofReal (1 - t) * volume A
                + ENNReal.ofReal t * volume B = ENNReal.ofReal t * volume B := by
            rw [hA0, mul_zero, zero_add]
          rw [hLHS]
          exact hle
      · by_cases hB0 : volume B = 0
        · obtain ⟨b0, hb0⟩ := hBne
          have hsub : (fun x => (1 - t) * x + t * b0) '' A ⊆
              (fun x => (1 - t) * x) '' A + (fun y => t * y) '' B := by
            rintro z ⟨y, hyA, rfl⟩
            exact Set.add_mem_add ⟨y, hyA, rfl⟩ ⟨b0, hb0, rfl⟩
          have hvol : volume ((fun x => (1 - t) * x + t * b0) '' A)
              = ENNReal.ofReal (1 - t) * volume A :=
            volume_image_affine_add_right A h1t'
          have hle : ENNReal.ofReal (1 - t) * volume A ≤
              volume ((fun x => (1 - t) * x) '' A + (fun y => t * y) '' B) := by
            rw [← hvol]
            exact measure_mono hsub
          have hLHS : ENNReal.ofReal (1 - t) * volume A
                + ENNReal.ofReal t * volume B
              = ENNReal.ofReal (1 - t) * volume A := by
            rw [hB0, mul_zero, add_zero]
          rw [hLHS]
          exact hle
        · have hAne0 : volume A ≠ 0 := hA0
          have hBne0 : volume B ≠ 0 := hB0
          have hLHSfin : ENNReal.ofReal (1 - t) * volume A
              + ENNReal.ofReal t * volume B ≠ ⊤ := by
            rw [ENNReal.add_ne_top]
            constructor
            · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hAfin
            · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBfin
          apply le_of_not_gt
          intro hlt
          have hRHSlt : volume ((fun x => (1 - t) * x) '' A
              + (fun y => t * y) '' B) < ⊤ :=
            lt_of_lt_of_le hlt le_top
          have hRHSfin : volume ((fun x => (1 - t) * x) '' A
              + (fun y => t * y) '' B) ≠ ⊤ :=
            lt_top_iff_ne_top.mp hRHSlt
          have hAtoPos : 0 < (volume A).toReal :=
            ENNReal.toReal_pos hAne0 hAfin
          have hBtoPos : 0 < (volume B).toReal :=
            ENNReal.toReal_pos hBne0 hBfin
          have hAeq : volume A = ENNReal.ofReal (volume A).toReal :=
            (ENNReal.ofReal_toReal hAfin).symm
          have hBeq : volume B = ENNReal.ofReal (volume B).toReal :=
            (ENNReal.ofReal_toReal hBfin).symm
          have hLHS_eq : ENNReal.ofReal (1 - t) * volume A
                + ENNReal.ofReal t * volume B
              = ENNReal.ofReal ((1 - t) * (volume A).toReal
                + t * (volume B).toReal) := by
            conv_lhs => rw [hAeq, hBeq, ← ENNReal.ofReal_mul h1t',
              ← ENNReal.ofReal_mul ht0']
            rw [← ENNReal.ofReal_add (mul_nonneg h1t' ENNReal.toReal_nonneg)
              (mul_nonneg ht0' ENNReal.toReal_nonneg)]
          have hceq : volume ((fun x => (1 - t) * x) '' A
                + (fun y => t * y) '' B)
              = ENNReal.ofReal (volume ((fun x => (1 - t) * x) '' A
                + (fun y => t * y) '' B)).toReal :=
            (ENNReal.ofReal_toReal hRHSfin).symm
          rw [hLHS_eq, hceq] at hlt
          have hDpos : 0 < (1 - t) * (volume A).toReal
              + t * (volume B).toReal := by
            apply add_pos
            · exact mul_pos h1t hAtoPos
            · exact mul_pos ht0 hBtoPos
          have hCreal : (volume ((fun x => (1 - t) * x) '' A
                + (fun y => t * y) '' B)).toReal
              < (1 - t) * (volume A).toReal + t * (volume B).toReal := by
            have h := (ENNReal.ofReal_lt_ofReal_iff hDpos).mp hlt
            exact h
          obtain ⟨r1, r2, hr1nn, hr1lt, hr2nn, hr2lt, hClt⟩ :=
            exists_lt_add_lt hAtoPos hBtoPos hCreal
          have hR1lt : ENNReal.ofReal r1 < volume A := by
            have h1 : ENNReal.ofReal r1
                < ENNReal.ofReal (volume A).toReal := by
              rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr1nn]
              exact hr1lt
            rw [ENNReal.ofReal_toReal hAfin] at h1
            exact h1
          have hR2lt : ENNReal.ofReal r2 < volume B := by
            have h1 : ENNReal.ofReal r2
                < ENNReal.ofReal (volume B).toReal := by
              rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg hr2nn]
              exact hr2lt
            rw [ENNReal.ofReal_toReal hBfin] at h1
            exact h1
          obtain ⟨K, hKA, hKcomp, hKR1⟩ :=
            hA.exists_lt_isCompact_of_ne_top hAfin hR1lt
          obtain ⟨L, hLB, hLcomp, hLR2⟩ :=
            hB.exists_lt_isCompact_of_ne_top hBfin hR2lt
          have hKpos : (0 : ℝ≥0∞) < volume K := by
            apply lt_of_le_of_lt _ hKR1
            exact zero_le
          have hLpos : (0 : ℝ≥0∞) < volume L := by
            apply lt_of_le_of_lt _ hLR2
            exact zero_le
          have hKne : K.Nonempty := by
            by_contra hcon
            rw [Set.not_nonempty_iff_eq_empty] at hcon
            rw [hcon] at hKpos
            simp at hKpos
          have hLne : L.Nonempty := by
            by_contra hcon
            rw [Set.not_nonempty_iff_eq_empty] at hcon
            rw [hcon] at hLpos
            simp at hLpos
          have hcomp := compact_brunn_minkowski_scaled ht0 ht1
            hKcomp hLcomp hKne hLne
          have hmono : (fun x => (1 - t) * x) '' K + (fun y => t * y) '' L ⊆
              (fun x => (1 - t) * x) '' A + (fun y => t * y) '' B := by
            apply Set.add_subset_add
            · exact Set.image_mono hKA
            · exact Set.image_mono hLB
          have hle2 : volume ((fun x => (1 - t) * x) '' K
                + (fun y => t * y) '' L)
              ≤ volume ((fun x => (1 - t) * x) '' A
                + (fun y => t * y) '' B) :=
            measure_mono hmono
          have hR12lt : ENNReal.ofReal ((1 - t) * r1 + t * r2)
              < ENNReal.ofReal (1 - t) * volume K
                + ENNReal.ofReal t * volume L := by
            have e1 : ENNReal.ofReal ((1 - t) * r1 + t * r2)
                = ENNReal.ofReal (1 - t) * ENNReal.ofReal r1
                  + ENNReal.ofReal t * ENNReal.ofReal r2 := by
              rw [ENNReal.ofReal_add (mul_nonneg h1t' hr1nn)
                (mul_nonneg ht0' hr2nn)]
              rw [ENNReal.ofReal_mul h1t', ENNReal.ofReal_mul ht0']
            rw [e1]
            apply ENNReal.add_lt_add
            · exact ENNReal.mul_lt_mul_right h1t_ne ENNReal.ofReal_ne_top hKR1
            · exact ENNReal.mul_lt_mul_right ht_ne ENNReal.ofReal_ne_top hLR2
          have hclt2 : volume ((fun x => (1 - t) * x) '' A
                + (fun y => t * y) '' B)
              < ENNReal.ofReal (1 - t) * volume K
                + ENNReal.ofReal t * volume L := by
            have h1 : volume ((fun x => (1 - t) * x) '' A
                  + (fun y => t * y) '' B)
                < ENNReal.ofReal ((1 - t) * r1 + t * r2) := by
              rw [hceq]
              have hnn : (0 : ℝ) ≤ (1 - t) * r1 + t * r2 := by
                apply add_nonneg
                · exact mul_nonneg h1t' hr1nn
                · exact mul_nonneg ht0' hr2nn
              have hpos2 : (0 : ℝ) < (1 - t) * r1 + t * r2 := by
                apply lt_of_le_of_lt _ hClt
                exact ENNReal.toReal_nonneg
              rw [ENNReal.ofReal_lt_ofReal_iff hpos2]
              exact hClt
            exact lt_trans h1 hR12lt
          have hcontra : volume ((fun x => (1 - t) * x) '' A
                + (fun y => t * y) '' B)
              < volume ((fun x => (1 - t) * x) '' A
                + (fun y => t * y) '' B) :=
            lt_of_lt_of_le hclt2 (le_trans hcomp hle2)
          exact (lt_irrefl _ hcontra).elim

private theorem lintegral_eq_lintegral_meas_lt_enNReal {α : Type*}
    [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} := by
  by_cases hinf : μ {x | f x = ⊤} = 0
  · have hf_toReal : Measurable fun x => (f x).toReal :=
      ENNReal.measurable_toReal.comp hf
    have hf_nn : 0 ≤ᵐ[μ] fun x => (f x).toReal :=
      Filter.Eventually.of_forall fun x => ENNReal.toReal_nonneg
    have hkey := MeasureTheory.lintegral_eq_lintegral_meas_lt μ hf_nn
      hf_toReal.aemeasurable
    have hmeas_top : MeasurableSet {x | f x = ⊤} :=
      hf (measurableSet_singleton ⊤)
    have hcongr : ∫⁻ x, f x ∂μ = ∫⁻ x, ENNReal.ofReal (f x).toReal ∂μ := by
      apply lintegral_congr_ae
      have hae : ∀ᵐ x ∂μ, f x ≠ ⊤ :=
        measure_eq_zero_iff_ae_notMem.mp hinf
      filter_upwards [hae] with x hx
      exact (ENNReal.ofReal_toReal hx).symm
    rw [hcongr, hkey]
    apply setLIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have htpos : (0 : ℝ) < t := ht
    have hset : {x | ENNReal.ofReal t < f x}
        = {x | t < (f x).toReal} ∪ {x | f x = ⊤} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      by_cases hx : f x = ⊤
      · simp [hx, ENNReal.ofReal_lt_top]
      · have hfin : f x ≠ ⊤ := hx
        have heq : f x = ENNReal.ofReal (f x).toReal :=
          (ENNReal.ofReal_toReal hfin).symm
        rw [heq]
        rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt htpos)]
        simp [hx]
    change μ {x | t < (f x).toReal} = μ {x | ENNReal.ofReal t < f x}
    rw [hset]
    apply le_antisymm
    · exact measure_mono Set.subset_union_left
    · calc μ ({x | t < (f x).toReal} ∪ {x | f x = ⊤})
            ≤ μ {x | t < (f x).toReal} + μ {x | f x = ⊤} :=
              measure_union_le _ _
        _ = μ {x | t < (f x).toReal} := by rw [hinf, add_zero]
  · have hpos : (0 : ℝ≥0∞) < μ {x | f x = ⊤} := by
      apply lt_of_le_of_ne'
      · exact zero_le
      · exact hinf
    have hpos' : μ {x | f x = ⊤} ≠ 0 := ne_of_gt hpos
    have hLHS : ∫⁻ x, f x ∂μ = ⊤ := by
      apply eq_top_iff.mpr
      calc (⊤ : ℝ≥0∞) = ∫⁻ _ in {x | f x = ⊤}, ⊤ ∂μ := by
            simp [lintegral_const, hpos']
        _ = ∫⁻ x in {x | f x = ⊤}, f x ∂μ := by
            apply setLIntegral_congr_fun
            · exact hf (measurableSet_singleton ⊤)
            · intro x hx
              exact hx.symm
        _ ≤ ∫⁻ x, f x ∂μ := setLIntegral_le_lintegral _ _
    have hRHS : ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} = ⊤ := by
      apply eq_top_iff.mpr
      have hle : ∀ t : ℝ, t ∈ Set.Ioi (0 : ℝ) →
          μ {x | f x = ⊤} ≤ μ {x | ENNReal.ofReal t < f x} := by
        intro t ht
        apply measure_mono
        intro x hx
        simp only [Set.mem_ofPred_eq] at hx ⊢
        rw [hx]
        exact ENNReal.ofReal_lt_top
      have hmono : ∫⁻ _ in Set.Ioi (0 : ℝ), μ {x | f x = ⊤} ∂volume
          ≤ ∫⁻ t in Set.Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} := by
        apply setLIntegral_mono' measurableSet_Ioi
        intro t ht
        exact hle t ht
      have hconst : ∫⁻ _ in Set.Ioi (0 : ℝ), μ {x | f x = ⊤} ∂volume = ⊤ := by
        rw [lintegral_const]
        simp [Real.volume_Ioi, hpos']
      rw [← hconst]
      exact hmono
    rw [hLHS, hRHS]

private theorem measurable_tail_measure {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun t : ℝ => volume {x : ℝ | ENNReal.ofReal t < f x} := by
  have h1 : Measurable fun p : ℝ × ℝ => ENNReal.ofReal p.1 :=
    ENNReal.measurable_ofReal.comp measurable_fst
  have h2 : Measurable fun p : ℝ × ℝ => f p.2 :=
    hf.comp measurable_snd
  have hs : MeasurableSet {p : ℝ × ℝ | ENNReal.ofReal p.1 < f p.2} :=
    measurableSet_lt h1 h2
  have hmeas : Measurable fun t : ℝ => volume {x : ℝ | (t, x) ∈
      {p : ℝ × ℝ | ENNReal.ofReal p.1 < f p.2}} :=
    measurable_measure_prodMk_left hs
  exact hmeas

private theorem setLIntegral_Ioi_scaling {F : ℝ → ℝ≥0∞} (hF : Measurable F)
    {a : ℝ} (ha : 0 < a) :
    ∫⁻ u in Set.Ioi (0 : ℝ), F (a * u)
      = (ENNReal.ofReal a)⁻¹ * ∫⁻ r in Set.Ioi (0 : ℝ), F r := by
  have hane : a ≠ 0 := ne_of_gt ha
  have hmeas_mul : Measurable fun u : ℝ => a * u :=
    measurable_const_mul a
  have hpre : (fun u : ℝ => a * u) ⁻¹' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor
    · intro h
      exact pos_of_mul_pos_right h (le_of_lt ha)
    · intro h
      exact mul_pos ha h
  have hmap := Real.map_volume_mul_left hane
  have h1 : ∫⁻ u in Set.Ioi (0 : ℝ), F (a * u) ∂volume
      = ∫⁻ r in Set.Ioi (0 : ℝ), F r ∂Measure.map (fun u => a * u) volume := by
    rw [setLIntegral_map measurableSet_Ioi hF hmeas_mul, hpre]
  rw [h1, hmap, setLIntegral_smul_measure]
  have hab : |a⁻¹| = a⁻¹ := abs_of_pos (inv_pos.mpr ha)
  rw [hab, ENNReal.ofReal_inv_of_pos ha, smul_eq_mul]

open scoped Pointwise in
private theorem superlevel_inclusion_1d {f g h : ℝ → ℝ≥0∞} {t : ℝ}
    (ht0 : 0 < t) (ht1 : t < 1)
    (hfgh : ∀ x y : ℝ, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    (fun x => (1 - t) * x) '' {x | ENNReal.ofReal r < f x}
      + (fun y => t * y) '' {y | ENNReal.ofReal s < g y}
      ⊆ {z | ENNReal.ofReal (r ^ (1 - t) * s ^ t) < h z} := by
  have h1t : (0 : ℝ) < 1 - t := by linarith
  have hrpow_pos : (0 : ℝ) < r ^ (1 - t) := Real.rpow_pos_of_pos hr _
  have hspow_pos : (0 : ℝ) < s ^ t := Real.rpow_pos_of_pos hs _
  have h1 : ENNReal.ofReal (r ^ (1 - t))
      = (ENNReal.ofReal r) ^ (1 - t) :=
    (ENNReal.ofReal_rpow_of_pos hr).symm
  have h2 : ENNReal.ofReal (s ^ t) = (ENNReal.ofReal s) ^ t :=
    (ENNReal.ofReal_rpow_of_pos hs).symm
  have h3 : ENNReal.ofReal (r ^ (1 - t) * s ^ t)
      = ENNReal.ofReal (r ^ (1 - t)) * ENNReal.ofReal (s ^ t) := by
    rw [ENNReal.ofReal_mul (le_of_lt hrpow_pos)]
  rintro z hz
  rw [Set.mem_add] at hz
  obtain ⟨a, ⟨x, hx, rfl⟩, b, ⟨y, hy, rfl⟩, rfl⟩ := hz
  simp only [Set.mem_ofPred_eq] at hx hy ⊢
  have hfx : ENNReal.ofReal r ^ (1 - t) < f x ^ (1 - t) :=
    (ENNReal.strictMono_rpow_of_pos h1t) hx
  have hgy : ENNReal.ofReal s ^ t < g y ^ t :=
    (ENNReal.strictMono_rpow_of_pos ht0) hy
  have hmul : ENNReal.ofReal r ^ (1 - t) * ENNReal.ofReal s ^ t
      < f x ^ (1 - t) * g y ^ t := by
    apply ENNReal.mul_lt_mul hfx hgy
  rw [← h1, ← h2, ← h3] at hmul
  have hsmul : (1 - t) • x + t • y = (1 - t) * x + t * y := by
    simp [smul_eq_mul]
  rw [← hsmul]
  exact lt_of_lt_of_le hmul (hfgh x y)

private theorem nonempty_superlevel_of_lt_sSup {f : ℝ → ℝ≥0∞} {r : ℝ}
    (h : ENNReal.ofReal r < sSup (Set.range f)) :
    {x | ENNReal.ofReal r < f x}.Nonempty := by
  by_contra hcon
  rw [Set.not_nonempty_iff_eq_empty] at hcon
  have hle : ∀ x : ℝ, f x ≤ ENNReal.ofReal r := by
    intro x
    by_contra hcon2
    have hlt : ENNReal.ofReal r < f x := lt_of_not_ge hcon2
    have hmem : x ∈ {x | ENNReal.ofReal r < f x} := hlt
    rw [hcon] at hmem
    simp at hmem
  have hsSup : sSup (Set.range f) ≤ ENNReal.ofReal r := by
    apply sSup_le
    intro a ha
    obtain ⟨x, rfl⟩ := ha
    exact hle x
  exact not_lt_of_ge hsSup h

private theorem prekopa_leindler_1d_real {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hfgh : ∀ x y : ℝ, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) :
    (∫⁻ x, f x ∂volume) ^ (1 - t) * (∫⁻ x, g x ∂volume) ^ t
      ≤ ∫⁻ x, h x ∂volume := by
  have h1t : (0 : ℝ) < 1 - t := by linarith
  by_cases hf0 : (∫⁻ x, f x ∂volume) = 0
  · have hF : (∫⁻ x, f x ∂volume) ^ (1 - t) = 0 := by
      rw [hf0]
      exact ENNReal.zero_rpow_of_pos h1t
    rw [hF, zero_mul]
    exact zero_le
  · by_cases hg0 : (∫⁻ x, g x ∂volume) = 0
    · have hG : (∫⁻ x, g x ∂volume) ^ t = 0 := by
        rw [hg0]
        exact ENNReal.zero_rpow_of_pos ht0
      rw [hG, mul_zero]
      exact zero_le
    · have hAne0 : (∫⁻ x, f x ∂volume) ≠ 0 := hf0
      have hBne0 : (∫⁻ x, g x ∂volume) ≠ 0 := hg0
      set Mf : ℝ≥0∞ := sSup (Set.range f) with hMfdef
      set Mg : ℝ≥0∞ := sSup (Set.range g) with hMgdef
      have hMf_nn : (0 : ℝ≥0∞) ≤ Mf := by
        have h0 : f 0 ≤ Mf := le_sSup (Set.mem_range_self 0)
        exact le_trans zero_le h0
      have hMg_nn : (0 : ℝ≥0∞) ≤ Mg := by
        have h0 : g 0 ≤ Mg := le_sSup (Set.mem_range_self 0)
        exact le_trans zero_le h0
      have hMf_ne : Mf ≠ 0 := by
        intro hcon
        have hzero : ∀ x : ℝ, f x = 0 := by
          intro x
          have hle : f x ≤ Mf := le_sSup (Set.mem_range_self x)
          rw [hcon] at hle
          exact le_antisymm hle zero_le
        have hint : (∫⁻ x, f x ∂volume) = 0 := by
          have : f = fun _ => 0 := funext hzero
          rw [this]
          exact lintegral_zero
        exact hAne0 hint
      have hMg_ne : Mg ≠ 0 := by
        intro hcon
        have hzero : ∀ x : ℝ, g x = 0 := by
          intro x
          have hle : g x ≤ Mg := le_sSup (Set.mem_range_self x)
          rw [hcon] at hle
          exact le_antisymm hle zero_le
        have hint : (∫⁻ x, g x ∂volume) = 0 := by
          have : g = fun _ => 0 := funext hzero
          rw [this]
          exact lintegral_zero
        exact hBne0 hint
      have hMf_pos : (0 : ℝ≥0∞) < Mf := lt_of_le_of_ne' hMf_nn hMf_ne
      have hMg_pos : (0 : ℝ≥0∞) < Mg := lt_of_le_of_ne' hMg_nn hMg_ne
      by_cases hMfTop : Mf = ⊤
      · by_cases hMgTop : Mg = ⊤
        · have hpow : ∀ u : ℝ, 0 < u → u ^ (1 - t) * u ^ t = u := by
            intro u hu
            have h1 : u ^ (1 - t) * u ^ t = u ^ ((1 - t) + t) := by
              rw [← Real.rpow_add hu]
            have h2 : (1 - t) + t = 1 := by ring
            rw [h1, h2, Real.rpow_one]
          have hpoint : ∀ u : ℝ, u ∈ Set.Ioi (0 : ℝ) →
              ENNReal.ofReal (1 - t)
                  * volume {x | ENNReal.ofReal u < f x}
                + ENNReal.ofReal t * volume {y | ENNReal.ofReal u < g y}
                ≤ volume {z | ENNReal.ofReal u < h z} := by
            intro u hu
            have hupos : (0 : ℝ) < u := hu
            have hrw : u ^ (1 - t) * u ^ t = u := hpow u hupos
            have hsub := superlevel_inclusion_1d ht0 ht1 hfgh hupos hupos
            rw [hrw] at hsub
            have hne1 : {x | ENNReal.ofReal u < f x}.Nonempty := by
              apply nonempty_superlevel_of_lt_sSup
              rw [← hMfdef, hMfTop]
              exact lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
            have hne2 : {y | ENNReal.ofReal u < g y}.Nonempty := by
              apply nonempty_superlevel_of_lt_sSup
              rw [← hMgdef, hMgTop]
              exact lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
            have hmeas1 : MeasurableSet {x | ENNReal.ofReal u < f x} :=
              measurableSet_lt measurable_const hf
            have hmeas2 : MeasurableSet {y | ENNReal.ofReal u < g y} :=
              measurableSet_lt measurable_const hg
            have hbm := measurable_brunn_minkowski_scaled ht0 ht1
              hmeas1 hmeas2 hne1 hne2
            exact le_trans hbm (measure_mono hsub)
          have hFmeas : Measurable fun t : ℝ =>
              volume {x : ℝ | ENNReal.ofReal t < f x} :=
            measurable_tail_measure hf
          have hGmeas : Measurable fun t : ℝ =>
              volume {y : ℝ | ENNReal.ofReal t < g y} :=
            measurable_tail_measure hg
          have hHmeas : Measurable fun t : ℝ =>
              volume {z : ℝ | ENNReal.ofReal t < h z} :=
            measurable_tail_measure hh
          have hlayF := lintegral_eq_lintegral_meas_lt_enNReal volume hf
          have hlayG := lintegral_eq_lintegral_meas_lt_enNReal volume hg
          have hlayH := lintegral_eq_lintegral_meas_lt_enNReal volume hh
          have hinter : ENNReal.ofReal (1 - t) * (∫⁻ x, f x ∂volume)
                + ENNReal.ofReal t * (∫⁻ x, g x ∂volume)
              ≤ ∫⁻ x, h x ∂volume := by
            rw [hlayF, hlayG, hlayH]
            have h1 : ENNReal.ofReal (1 - t)
                  * ∫⁻ u in Set.Ioi (0 : ℝ),
                    volume {x | ENNReal.ofReal u < f x}
                = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 - t)
                    * volume {x | ENNReal.ofReal u < f x} :=
              (lintegral_const_mul _ hFmeas).symm
            have h2 : ENNReal.ofReal t
                  * ∫⁻ u in Set.Ioi (0 : ℝ),
                    volume {y | ENNReal.ofReal u < g y}
                = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal t
                    * volume {y | ENNReal.ofReal u < g y} :=
              (lintegral_const_mul _ hGmeas).symm
            have hF'' : Measurable fun u : ℝ => ENNReal.ofReal (1 - t)
                * volume {x : ℝ | ENNReal.ofReal u < f x} :=
              hFmeas.const_mul _
            rw [h1, h2, ← lintegral_add_left hF'' _]
            apply setLIntegral_mono' measurableSet_Ioi
            intro u hu
            exact hpoint u hu
          exact le_trans (ennreal_geom_mean_le_arith_mean2 _ _ ht0 ht1) hinter
        · have hlayG := lintegral_eq_lintegral_meas_lt_enNReal volume hg
          have hlayH := lintegral_eq_lintegral_meas_lt_enNReal volume hh
          have hex : ∃ d : ℝ, 0 < d ∧ (0 : ℝ≥0∞)
              < volume {y | ENNReal.ofReal d < g y} := by
            by_contra hcon
            have hzero : ∀ d : ℝ, d ∈ Set.Ioi (0 : ℝ) →
                volume {y | ENNReal.ofReal d < g y} = 0 := by
              intro d hd
              have hdpos : (0 : ℝ) < d := hd
              by_contra hne
              have hpos : (0 : ℝ≥0∞)
                  < volume {y | ENNReal.ofReal d < g y} := by
                apply lt_of_le_of_ne'
                · exact zero_le
                · exact hne
              exact hcon ⟨d, hdpos, hpos⟩
            have hint : (∫⁻ x, g x ∂volume) = 0 := by
              rw [hlayG]
              have hcongr : (∫⁻ t in Set.Ioi (0 : ℝ),
                    volume {y | ENNReal.ofReal t < g y})
                  = ∫⁻ t in Set.Ioi (0 : ℝ), 0 := by
                apply setLIntegral_congr_fun measurableSet_Ioi
                intro t ht
                exact hzero t ht
              rw [hcongr]
              simp
            exact hBne0 hint
          obtain ⟨d, hdpos, hGdpos⟩ := hex
          have hdtpos : (0 : ℝ) < d ^ t := Real.rpow_pos_of_pos hdpos _
          have hdtne : d ^ t ≠ 0 := ne_of_gt hdtpos
          have ht_pos : (0 : ℝ≥0∞) < ENNReal.ofReal t := by
            rw [ENNReal.ofReal_pos]
            exact ht0
          have hcpos : (0 : ℝ≥0∞)
              < ENNReal.ofReal t * volume {y | ENNReal.ofReal d < g y} :=
            ENNReal.mul_pos (ne_of_gt ht_pos) (ne_of_gt hGdpos)
          have hpoint : ∀ u : ℝ, u ∈ Set.Ioi (0 : ℝ) →
              ENNReal.ofReal t * volume {y | ENNReal.ofReal d < g y}
                ≤ volume {z | ENNReal.ofReal u < h z} := by
            intro u hu
            have hupos : (0 : ℝ) < u := hu
            have h1tne : (1 : ℝ) - t ≠ 0 := ne_of_gt h1t
            set r : ℝ := (u / d ^ t) ^ ((1 - t)⁻¹) with hrdef
            have hudt : (0 : ℝ) < u / d ^ t := div_pos hupos hdtpos
            have hrpos : (0 : ℝ) < r := Real.rpow_pos_of_pos hudt _
            have hrrw : r ^ (1 - t) * d ^ t = u := by
              have e1 : r ^ (1 - t) = u / d ^ t := by
                have h := (Real.eq_rpow_inv (le_of_lt hrpos)
                  (le_of_lt hudt) h1tne).mp hrdef
                exact h
              rw [e1]
              rw [div_mul_cancel₀ u hdtne]
            have hsub := superlevel_inclusion_1d ht0 ht1 hfgh hrpos hdpos
            rw [hrrw] at hsub
            have hne1 : {x | ENNReal.ofReal r < f x}.Nonempty := by
              apply nonempty_superlevel_of_lt_sSup
              rw [← hMfdef, hMfTop]
              exact lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
            have hne2 : {y | ENNReal.ofReal d < g y}.Nonempty := by
              by_contra hcon
              rw [Set.not_nonempty_iff_eq_empty] at hcon
              rw [hcon] at hGdpos
              simp at hGdpos
            have hmeas1 : MeasurableSet {x | ENNReal.ofReal r < f x} :=
              measurableSet_lt measurable_const hf
            have hmeas2 : MeasurableSet {y | ENNReal.ofReal d < g y} :=
              measurableSet_lt measurable_const hg
            have hbm := measurable_brunn_minkowski_scaled ht0 ht1
              hmeas1 hmeas2 hne1 hne2
            have hle := le_trans hbm (measure_mono hsub)
            exact le_trans (le_add_of_nonneg_left zero_le) hle
          have hHtop : ∫⁻ x, h x ∂volume = ⊤ := by
            rw [hlayH]
            apply eq_top_iff.mpr
            have hmono : ∫⁻ _ in Set.Ioi (0 : ℝ),
                  ENNReal.ofReal t * volume {y | ENNReal.ofReal d < g y}
                  ∂volume
                ≤ ∫⁻ u in Set.Ioi (0 : ℝ),
                  volume {z | ENNReal.ofReal u < h z} := by
              apply setLIntegral_mono' measurableSet_Ioi
              intro u hu
              exact hpoint u hu
            have hconst : ∫⁻ _ in Set.Ioi (0 : ℝ),
                  ENNReal.ofReal t * volume {y | ENNReal.ofReal d < g y}
                  ∂volume = ⊤ := by
              rw [lintegral_const, Measure.restrict_apply_univ]
              have hvol : volume (Set.Ioi (0 : ℝ)) = ⊤ := Real.volume_Ioi
              rw [hvol]
              have hne : ENNReal.ofReal t
                  * volume {y | ENNReal.ofReal d < g y} ≠ 0 :=
                ne_of_gt hcpos
              rw [mul_comm]
              exact ENNReal.top_mul hne
            rw [← hconst]
            exact hmono
          rw [hHtop]
          exact le_top
      · by_cases hMgTop : Mg = ⊤
        · have hlayF := lintegral_eq_lintegral_meas_lt_enNReal volume hf
          have hlayH := lintegral_eq_lintegral_meas_lt_enNReal volume hh
          have hex : ∃ c : ℝ, 0 < c ∧ (0 : ℝ≥0∞)
              < volume {x | ENNReal.ofReal c < f x} := by
            by_contra hcon
            have hzero : ∀ c : ℝ, c ∈ Set.Ioi (0 : ℝ) →
                volume {x | ENNReal.ofReal c < f x} = 0 := by
              intro c hc
              have hcpos : (0 : ℝ) < c := hc
              by_contra hne
              have hpos : (0 : ℝ≥0∞)
                  < volume {x | ENNReal.ofReal c < f x} := by
                apply lt_of_le_of_ne'
                · exact zero_le
                · exact hne
              exact hcon ⟨c, hcpos, hpos⟩
            have hint : (∫⁻ x, f x ∂volume) = 0 := by
              rw [hlayF]
              have hcongr : (∫⁻ t in Set.Ioi (0 : ℝ),
                    volume {x | ENNReal.ofReal t < f x})
                  = ∫⁻ t in Set.Ioi (0 : ℝ), 0 := by
                apply setLIntegral_congr_fun measurableSet_Ioi
                intro t ht
                exact hzero t ht
              rw [hcongr]
              simp
            exact hAne0 hint
          obtain ⟨c, hc0, hFcpos⟩ := hex
          have hctpos : (0 : ℝ) < c ^ (1 - t) := Real.rpow_pos_of_pos hc0 _
          have hctne : c ^ (1 - t) ≠ 0 := ne_of_gt hctpos
          have htne : t ≠ 0 := ne_of_gt ht0
          have h1t_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 - t) := by
            rw [ENNReal.ofReal_pos]
            exact h1t
          have hcpos : (0 : ℝ≥0∞)
              < ENNReal.ofReal (1 - t) * volume {x | ENNReal.ofReal c < f x} :=
            ENNReal.mul_pos (ne_of_gt h1t_pos) (ne_of_gt hFcpos)
          have hpoint : ∀ u : ℝ, u ∈ Set.Ioi (0 : ℝ) →
              ENNReal.ofReal (1 - t) * volume {x | ENNReal.ofReal c < f x}
                ≤ volume {z | ENNReal.ofReal u < h z} := by
            intro u hu
            have hupos : (0 : ℝ) < u := hu
            set s : ℝ := (u / c ^ (1 - t)) ^ (t⁻¹) with hsdef
            have huct : (0 : ℝ) < u / c ^ (1 - t) := div_pos hupos hctpos
            have hspos : (0 : ℝ) < s := Real.rpow_pos_of_pos huct _
            have hsrw : c ^ (1 - t) * s ^ t = u := by
              have e1 : s ^ t = u / c ^ (1 - t) := by
                have h := (Real.eq_rpow_inv (le_of_lt hspos)
                  (le_of_lt huct) htne).mp hsdef
                exact h
              rw [e1, mul_comm (c ^ (1 - t)), div_mul_cancel₀ u hctne]
            have hsub := superlevel_inclusion_1d ht0 ht1 hfgh hc0 hspos
            rw [hsrw] at hsub
            have hne1 : {x | ENNReal.ofReal c < f x}.Nonempty := by
              by_contra hcon
              rw [Set.not_nonempty_iff_eq_empty] at hcon
              rw [hcon] at hFcpos
              simp at hFcpos
            have hne2 : {y | ENNReal.ofReal s < g y}.Nonempty := by
              apply nonempty_superlevel_of_lt_sSup
              rw [← hMgdef, hMgTop]
              exact lt_top_iff_ne_top.mpr ENNReal.ofReal_ne_top
            have hmeas1 : MeasurableSet {x | ENNReal.ofReal c < f x} :=
              measurableSet_lt measurable_const hf
            have hmeas2 : MeasurableSet {y | ENNReal.ofReal s < g y} :=
              measurableSet_lt measurable_const hg
            have hbm := measurable_brunn_minkowski_scaled ht0 ht1
              hmeas1 hmeas2 hne1 hne2
            have hle := le_trans hbm (measure_mono hsub)
            exact le_trans (le_add_of_nonneg_right zero_le) hle
          have hHtop : ∫⁻ x, h x ∂volume = ⊤ := by
            rw [hlayH]
            apply eq_top_iff.mpr
            have hmono : ∫⁻ _ in Set.Ioi (0 : ℝ),
                  ENNReal.ofReal (1 - t) * volume {x | ENNReal.ofReal c < f x}
                  ∂volume
                ≤ ∫⁻ u in Set.Ioi (0 : ℝ),
                  volume {z | ENNReal.ofReal u < h z} := by
              apply setLIntegral_mono' measurableSet_Ioi
              intro u hu
              exact hpoint u hu
            have hconst : ∫⁻ _ in Set.Ioi (0 : ℝ),
                  ENNReal.ofReal (1 - t) * volume {x | ENNReal.ofReal c < f x}
                  ∂volume = ⊤ := by
              rw [lintegral_const, Measure.restrict_apply_univ]
              have hvol : volume (Set.Ioi (0 : ℝ)) = ⊤ := Real.volume_Ioi
              rw [hvol]
              have hne : ENNReal.ofReal (1 - t)
                  * volume {x | ENNReal.ofReal c < f x} ≠ 0 :=
                ne_of_gt hcpos
              rw [mul_comm]
              exact ENNReal.top_mul hne
            rw [← hconst]
            exact hmono
          rw [hHtop]
          exact le_top
        · have h1t' : (0 : ℝ) ≤ 1 - t := le_of_lt h1t
          have ht0' : (0 : ℝ) ≤ t := le_of_lt ht0
          have hApos : (0 : ℝ) < Mf.toReal := ENNReal.toReal_pos hMf_ne hMfTop
          have hBpos : (0 : ℝ) < Mg.toReal := ENNReal.toReal_pos hMg_ne hMgTop
          have hMf_eq : Mf = ENNReal.ofReal Mf.toReal :=
            (ENNReal.ofReal_toReal hMfTop).symm
          have hMg_eq : Mg = ENNReal.ofReal Mg.toReal :=
            (ENNReal.ofReal_toReal hMgTop).symm
          set A : ℝ := Mf.toReal
          set B : ℝ := Mg.toReal
          set C : ℝ := A ^ (1 - t) * B ^ t with hCdef
          have hCpos : (0 : ℝ) < C :=
            mul_pos (Real.rpow_pos_of_pos hApos _) (Real.rpow_pos_of_pos hBpos _)
          have hkey : ∀ u : ℝ, 0 < u → (A * u) ^ (1 - t) * (B * u) ^ t = C * u := by
            intro u hu
            have e1 : (A * u) ^ (1 - t) = A ^ (1 - t) * u ^ (1 - t) :=
              Real.mul_rpow (le_of_lt hApos) (le_of_lt hu)
            have e2 : (B * u) ^ t = B ^ t * u ^ t :=
              Real.mul_rpow (le_of_lt hBpos) (le_of_lt hu)
            have e3 : u ^ (1 - t) * u ^ t = u := by
              have h1 : u ^ (1 - t) * u ^ t = u ^ ((1 - t) + t) := by
                rw [← Real.rpow_add hu]
              have h2 : (1 - t) + t = 1 := by ring
              rw [h1, h2, Real.rpow_one]
            rw [e1, e2, hCdef]
            have hring : A ^ (1 - t) * u ^ (1 - t) * (B ^ t * u ^ t)
                = (A ^ (1 - t) * B ^ t) * (u ^ (1 - t) * u ^ t) := by ring
            rw [hring, e3]
          have hpoint : ∀ u : ℝ, u ∈ Set.Ioi (0 : ℝ) →
              ENNReal.ofReal (1 - t) * volume {x | ENNReal.ofReal (A * u) < f x}
                + ENNReal.ofReal t * volume {y | ENNReal.ofReal (B * u) < g y}
                ≤ volume {z | ENNReal.ofReal (C * u) < h z} := by
            intro u hu
            have hupos : (0 : ℝ) < u := hu
            have hr : (0 : ℝ) < A * u := mul_pos hApos hupos
            have hs : (0 : ℝ) < B * u := mul_pos hBpos hupos
            by_cases hu1 : u < 1
            · have hrA : A * u < A := by
                have hlt := mul_lt_mul_of_pos_left hu1 hApos
                rwa [mul_one] at hlt
              have hsB : B * u < B := by
                have hlt := mul_lt_mul_of_pos_left hu1 hBpos
                rwa [mul_one] at hlt
              have hne1 : {x | ENNReal.ofReal (A * u) < f x}.Nonempty := by
                apply nonempty_superlevel_of_lt_sSup
                rw [← hMfdef, hMf_eq]
                rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt hr)]
                exact hrA
              have hne2 : {y | ENNReal.ofReal (B * u) < g y}.Nonempty := by
                apply nonempty_superlevel_of_lt_sSup
                rw [← hMgdef, hMg_eq]
                rw [ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_lt hs)]
                exact hsB
              have hmeas1 : MeasurableSet {x | ENNReal.ofReal (A * u) < f x} :=
                measurableSet_lt measurable_const hf
              have hmeas2 : MeasurableSet {y | ENNReal.ofReal (B * u) < g y} :=
                measurableSet_lt measurable_const hg
              have hbm := measurable_brunn_minkowski_scaled ht0 ht1
                hmeas1 hmeas2 hne1 hne2
              have hsub := superlevel_inclusion_1d ht0 ht1 hfgh hr hs
              rw [hkey u hupos] at hsub
              exact le_trans hbm (measure_mono hsub)
            · push Not at hu1
              have hAu : A ≤ A * u := by
                conv_lhs => rw [← mul_one A]
                exact mul_le_mul_of_nonneg_left hu1 (le_of_lt hApos)
              have hBu : B ≤ B * u := by
                conv_lhs => rw [← mul_one B]
                exact mul_le_mul_of_nonneg_left hu1 (le_of_lt hBpos)
              have hempty1 : {x | ENNReal.ofReal (A * u) < f x} = ∅ := by
                rw [Set.eq_empty_iff_forall_notMem]
                intro x hx
                simp only [Set.mem_ofPred_eq] at hx
                have hfx : f x ≤ Mf := le_sSup (Set.mem_range_self x)
                rw [hMf_eq] at hfx
                have hle : ENNReal.ofReal A ≤ ENNReal.ofReal (A * u) :=
                  ENNReal.ofReal_le_ofReal hAu
                exact absurd (lt_of_le_of_lt (le_trans hfx hle) hx) (lt_irrefl _)
              have hempty2 : {y | ENNReal.ofReal (B * u) < g y} = ∅ := by
                rw [Set.eq_empty_iff_forall_notMem]
                intro y hy
                simp only [Set.mem_ofPred_eq] at hy
                have hgy : g y ≤ Mg := le_sSup (Set.mem_range_self y)
                rw [hMg_eq] at hgy
                have hle : ENNReal.ofReal B ≤ ENNReal.ofReal (B * u) :=
                  ENNReal.ofReal_le_ofReal hBu
                exact absurd (lt_of_le_of_lt (le_trans hgy hle) hy) (lt_irrefl _)
              rw [hempty1, hempty2, measure_empty, mul_zero, mul_zero, add_zero]
              exact zero_le
          have hFmeas : Measurable fun t : ℝ =>
              volume {x : ℝ | ENNReal.ofReal t < f x} :=
            measurable_tail_measure hf
          have hGmeas : Measurable fun t : ℝ =>
              volume {y : ℝ | ENNReal.ofReal t < g y} :=
            measurable_tail_measure hg
          have hHmeas : Measurable fun t : ℝ =>
              volume {z : ℝ | ENNReal.ofReal t < h z} :=
            measurable_tail_measure hh
          have hlayF := lintegral_eq_lintegral_meas_lt_enNReal volume hf
          have hlayG := lintegral_eq_lintegral_meas_lt_enNReal volume hg
          have hlayH := lintegral_eq_lintegral_meas_lt_enNReal volume hh
          have hFscale : ∫⁻ u in Set.Ioi (0 : ℝ),
                volume {x | ENNReal.ofReal (A * u) < f x}
              = (ENNReal.ofReal A)⁻¹ * ∫⁻ x, f x ∂volume := by
            have hsc := setLIntegral_Ioi_scaling hFmeas hApos
            rw [hlayF]
            exact hsc
          have hGscale : ∫⁻ u in Set.Ioi (0 : ℝ),
                volume {y | ENNReal.ofReal (B * u) < g y}
              = (ENNReal.ofReal B)⁻¹ * ∫⁻ x, g x ∂volume := by
            have hsc := setLIntegral_Ioi_scaling hGmeas hBpos
            rw [hlayG]
            exact hsc
          have hHscale : ∫⁻ u in Set.Ioi (0 : ℝ),
                volume {z | ENNReal.ofReal (C * u) < h z}
              = (ENNReal.ofReal C)⁻¹ * ∫⁻ x, h x ∂volume := by
            have hsc := setLIntegral_Ioi_scaling hHmeas hCpos
            rw [hlayH]
            exact hsc
          have hFcomp : Measurable fun u : ℝ =>
              volume {x : ℝ | ENNReal.ofReal (A * u) < f x} :=
            hFmeas.comp (measurable_const_mul A)
          have hGcomp : Measurable fun u : ℝ =>
              volume {y : ℝ | ENNReal.ofReal (B * u) < g y} :=
            hGmeas.comp (measurable_const_mul B)
          have hinter : ENNReal.ofReal (1 - t)
                * ((ENNReal.ofReal A)⁻¹ * ∫⁻ x, f x ∂volume)
              + ENNReal.ofReal t * ((ENNReal.ofReal B)⁻¹ * ∫⁻ x, g x ∂volume)
              ≤ (ENNReal.ofReal C)⁻¹ * ∫⁻ x, h x ∂volume := by
            rw [← hFscale, ← hGscale, ← hHscale]
            have h1 : ENNReal.ofReal (1 - t)
                  * ∫⁻ u in Set.Ioi (0 : ℝ),
                    volume {x | ENNReal.ofReal (A * u) < f x}
                = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (1 - t)
                    * volume {x | ENNReal.ofReal (A * u) < f x} :=
              (lintegral_const_mul _ hFcomp).symm
            have h2 : ENNReal.ofReal t
                  * ∫⁻ u in Set.Ioi (0 : ℝ),
                    volume {y | ENNReal.ofReal (B * u) < g y}
                = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal t
                    * volume {y | ENNReal.ofReal (B * u) < g y} :=
              (lintegral_const_mul _ hGcomp).symm
            have hF'' : Measurable fun u : ℝ => ENNReal.ofReal (1 - t)
                * volume {x : ℝ | ENNReal.ofReal (A * u) < f x} :=
              hFcomp.const_mul _
            rw [h1, h2, ← lintegral_add_left hF'' _]
            apply setLIntegral_mono' measurableSet_Ioi
            intro u hu
            exact hpoint u hu
          have ha0 : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.mpr hApos).ne'
          have haT : ENNReal.ofReal A ≠ ⊤ := ENNReal.ofReal_ne_top
          have hb0 : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.mpr hBpos).ne'
          have hbT : ENNReal.ofReal B ≠ ⊤ := ENNReal.ofReal_ne_top
          have hc0 : ENNReal.ofReal C ≠ 0 := (ENNReal.ofReal_pos.mpr hCpos).ne'
          have hcT : ENNReal.ofReal C ≠ ⊤ := ENNReal.ofReal_ne_top
          have hc_eq : ENNReal.ofReal C
              = (ENNReal.ofReal A) ^ (1 - t) * (ENNReal.ofReal B) ^ t := by
            rw [hCdef, ENNReal.ofReal_mul (Real.rpow_nonneg (le_of_lt hApos) _),
              ← ENNReal.ofReal_rpow_of_pos hApos,
              ← ENNReal.ofReal_rpow_of_pos hBpos]
          have eX : ((ENNReal.ofReal A)⁻¹ * ∫⁻ x, f x ∂volume) ^ (1 - t)
              = (ENNReal.ofReal A)⁻¹ ^ (1 - t)
                * (∫⁻ x, f x ∂volume) ^ (1 - t) :=
            ENNReal.mul_rpow_of_nonneg _ _ h1t'
          have eY : ((ENNReal.ofReal B)⁻¹ * ∫⁻ x, g x ∂volume) ^ t
              = (ENNReal.ofReal B)⁻¹ ^ t * (∫⁻ x, g x ∂volume) ^ t :=
            ENNReal.mul_rpow_of_nonneg _ _ ht0'
          have hAa : (ENNReal.ofReal A) ^ (1 - t)
              * (ENNReal.ofReal A)⁻¹ ^ (1 - t) = 1 := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ h1t',
              ENNReal.mul_inv_cancel ha0 haT, ENNReal.one_rpow]
          have hBb : (ENNReal.ofReal B) ^ t * (ENNReal.ofReal B)⁻¹ ^ t = 1 := by
            rw [← ENNReal.mul_rpow_of_nonneg _ _ ht0',
              ENNReal.mul_inv_cancel hb0 hbT, ENNReal.one_rpow]
          have hkey2 : (∫⁻ x, f x ∂volume) ^ (1 - t)
                * (∫⁻ x, g x ∂volume) ^ t
              = ENNReal.ofReal C
                * (((ENNReal.ofReal A)⁻¹ * ∫⁻ x, f x ∂volume) ^ (1 - t)
                  * ((ENNReal.ofReal B)⁻¹ * ∫⁻ x, g x ∂volume) ^ t) := by
            rw [hc_eq, eX, eY]
            have hring : ((ENNReal.ofReal A) ^ (1 - t)
                  * (ENNReal.ofReal B) ^ t)
                  * (((ENNReal.ofReal A)⁻¹ ^ (1 - t)
                    * (∫⁻ x, f x ∂volume) ^ (1 - t))
                    * ((ENNReal.ofReal B)⁻¹ ^ t * (∫⁻ x, g x ∂volume) ^ t))
                = ((ENNReal.ofReal A) ^ (1 - t)
                    * (ENNReal.ofReal A)⁻¹ ^ (1 - t))
                  * ((ENNReal.ofReal B) ^ t * (ENNReal.ofReal B)⁻¹ ^ t)
                  * ((∫⁻ x, f x ∂volume) ^ (1 - t)
                    * (∫⁻ x, g x ∂volume) ^ t) := by ring
            rw [hring, hAa, hBb, one_mul, one_mul]
          calc (∫⁻ x, f x ∂volume) ^ (1 - t) * (∫⁻ x, g x ∂volume) ^ t
              = ENNReal.ofReal C
                * (((ENNReal.ofReal A)⁻¹ * ∫⁻ x, f x ∂volume) ^ (1 - t)
                  * ((ENNReal.ofReal B)⁻¹ * ∫⁻ x, g x ∂volume) ^ t) := hkey2
            _ ≤ ENNReal.ofReal C
                * (ENNReal.ofReal (1 - t)
                  * ((ENNReal.ofReal A)⁻¹ * ∫⁻ x, f x ∂volume)
                  + ENNReal.ofReal t
                    * ((ENNReal.ofReal B)⁻¹ * ∫⁻ x, g x ∂volume)) := by
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact ennreal_geom_mean_le_arith_mean2 _ _ ht0 ht1
            _ ≤ ENNReal.ofReal C
                * ((ENNReal.ofReal C)⁻¹ * ∫⁻ x, h x ∂volume) :=
                mul_le_mul_of_nonneg_left hinter (by positivity)
            _ = ∫⁻ x, h x ∂volume := by
                rw [← mul_assoc, ENNReal.mul_inv_cancel hc0 hcT, one_mul]

/-- The Prékopa–Leindler property for a measure `μ` on `E`: the integral
inequality holds for every `0 < t < 1` and all measurable `f g h` satisfying
the pointwise geometric-mean bound. -/
def PLProp (E : Type*) [Add E] [SMul ℝ E] [MeasurableSpace E]
    (μ : Measure E) : Prop :=
  ∀ {t : ℝ} (_ : 0 < t) (_ : t < 1) {f g h : E → ℝ≥0∞},
    Measurable f → Measurable g → Measurable h →
    (∀ x y : E, f x ^ (1 - t) * g y ^ t ≤ h ((1 - t) • x + t • y)) →
    (∫⁻ x, f x ∂μ) ^ (1 - t) * (∫⁻ x, g x ∂μ) ^ t ≤ ∫⁻ x, h x ∂μ

private theorem pl_one_dim : PLProp ℝ volume := by
  intro t ht0 ht1 f g h hf hg hh hfgh
  exact prekopa_leindler_1d_real ht0 ht1 hf hg hh hfgh

/-- Prékopa–Leindler for a product measure from the two factors (Fubini step:
apply the second-factor case to slices, then the first-factor case to the
slice integrals). -/
private theorem pl_prod {E₁ E₂ : Type*} [Add E₁] [SMul ℝ E₁] [Add E₂] [SMul ℝ E₂]
    [MeasurableSpace E₁] [MeasurableSpace E₂]
    {μ₁ : Measure E₁} {μ₂ : Measure E₂} [SFinite μ₂]
    (h₁ : PLProp E₁ μ₁) (h₂ : PLProp E₂ μ₂) :
    PLProp (E₁ × E₂) (μ₁.prod μ₂) := by
  intro t ht0 ht1 f g h hf hg hh hfgh
  set F : E₁ → ℝ≥0∞ := fun x₁ => ∫⁻ x₂, f (x₁, x₂) ∂μ₂
  set G : E₁ → ℝ≥0∞ := fun y₁ => ∫⁻ y₂, g (y₁, y₂) ∂μ₂
  set H : E₁ → ℝ≥0∞ := fun z₁ => ∫⁻ z₂, h (z₁, z₂) ∂μ₂
  have hF : Measurable F := hf.lintegral_prod_right'
  have hG : Measurable G := hg.lintegral_prod_right'
  have hH : Measurable H := hh.lintegral_prod_right'
  have hFGH : ∀ x₁ y₁ : E₁,
      F x₁ ^ (1 - t) * G y₁ ^ t ≤ H ((1 - t) • x₁ + t • y₁) := by
    intro x₁ y₁
    have hfx : Measurable fun u : E₂ => f (x₁, u) :=
      hf.comp (measurable_prodMk_left (x := x₁))
    have hgy : Measurable fun v : E₂ => g (y₁, v) :=
      hg.comp (measurable_prodMk_left (x := y₁))
    have hhz : Measurable fun w : E₂ => h ((1 - t) • x₁ + t • y₁, w) :=
      hh.comp (measurable_prodMk_left (x := (1 - t) • x₁ + t • y₁))
    have hsl := h₂ ht0 ht1 hfx hgy hhz (fun u v => ?_)
    · exact hsl
    · have hCe := hfgh (x₁, u) (y₁, v)
      have harg : (1 - t) • (x₁, u) + t • (y₁, v)
          = ((1 - t) • x₁ + t • y₁, (1 - t) • u + t • v) := by
        rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk]
      rw [harg] at hCe
      exact hCe
  have hmain := h₁ ht0 ht1 hF hG hH hFGH
  rw [show (∫⁻ x₁, F x₁ ∂μ₁) = ∫⁻ z, f z ∂(μ₁.prod μ₂) from
    (lintegral_prod f hf.aemeasurable).symm,
    show (∫⁻ y₁, G y₁ ∂μ₁) = ∫⁻ z, g z ∂(μ₁.prod μ₂) from
    (lintegral_prod g hg.aemeasurable).symm,
    show (∫⁻ z₁, H z₁ ∂μ₁) = ∫⁻ z, h z ∂(μ₁.prod μ₂) from
    (lintegral_prod h hh.aemeasurable).symm] at hmain
  exact hmain

/-- Transport Prékopa–Leindler along a measure-preserving measurable
equivalence that respects affine combinations. -/
private theorem pl_map {E F : Type*} [Add E] [SMul ℝ E] [Add F] [SMul ℝ F]
    [MeasurableSpace E] [MeasurableSpace F]
    {μ : Measure E} {ν : Measure F} (e : E ≃ᵐ F)
    (hmeas : MeasurePreserving e μ ν)
    (hcombo : ∀ (a b : ℝ) (x y : E), e (a • x + b • y) = a • e x + b • e y)
    (hPL : PLProp F ν) : PLProp E μ := by
  intro t ht0 ht1 f g h hf hg hh hfgh
  set F' : F → ℝ≥0∞ := fun X => f (e.symm X)
  set G' : F → ℝ≥0∞ := fun Y => g (e.symm Y)
  set H' : F → ℝ≥0∞ := fun Z => h (e.symm Z)
  have hF' : Measurable F' := hf.comp e.symm.measurable
  have hG' : Measurable G' := hg.comp e.symm.measurable
  have hH' : Measurable H' := hh.comp e.symm.measurable
  have hFGH : ∀ X Y : F,
      F' X ^ (1 - t) * G' Y ^ t ≤ H' ((1 - t) • X + t • Y) := by
    intro X Y
    have hCe := hfgh (e.symm X) (e.symm Y)
    have harg : e.symm ((1 - t) • X + t • Y)
        = (1 - t) • e.symm X + t • e.symm Y := by
      have h1 : e ((1 - t) • e.symm X + t • e.symm Y)
          = (1 - t) • X + t • Y := by
        rw [hcombo]
        simp [e.apply_symm_apply]
      have h2 := congrArg e.symm h1
      rw [e.symm_apply_apply] at h2
      exact h2.symm
    have hH'' : H' ((1 - t) • X + t • Y)
        = h ((1 - t) • e.symm X + t • e.symm Y) := congrArg h harg
    rw [hH'']
    exact hCe
  have hmain := hPL ht0 ht1 hF' hG' hH' hFGH
  have eF : (∫⁻ X, F' X ∂ν) = ∫⁻ x, f x ∂μ := by
    have h1 : ∫⁻ X, F' X ∂ν = ∫⁻ X, F' X ∂(Measure.map e μ) := by
      rw [hmeas.map_eq]
    rw [h1, lintegral_map hF' hmeas.measurable]
    apply lintegral_congr_ae
    filter_upwards with x
    exact congrArg f (e.symm_apply_apply x)
  have eG : (∫⁻ Y, G' Y ∂ν) = ∫⁻ y, g y ∂μ := by
    have h1 : ∫⁻ Y, G' Y ∂ν = ∫⁻ Y, G' Y ∂(Measure.map e μ) := by
      rw [hmeas.map_eq]
    rw [h1, lintegral_map hG' hmeas.measurable]
    apply lintegral_congr_ae
    filter_upwards with x
    exact congrArg g (e.symm_apply_apply x)
  have eH : (∫⁻ Z, H' Z ∂ν) = ∫⁻ z, h z ∂μ := by
    have h1 : ∫⁻ Z, H' Z ∂ν = ∫⁻ Z, H' Z ∂(Measure.map e μ) := by
      rw [hmeas.map_eq]
    rw [h1, lintegral_map hH' hmeas.measurable]
    apply lintegral_congr_ae
    filter_upwards with x
    exact congrArg h (e.symm_apply_apply x)
  rw [eF, eG, eH] at hmain
  exact hmain

/-- Prékopa–Leindler on `Fin n → ℝ` by induction: the base case is a Dirac
measure on a singleton; the step splits off one coordinate. -/
private theorem pl_fin_zero : PLProp (Fin 0 → ℝ) volume := by
  intro t ht0 ht1 f g h hf hg hh hfgh
  have hvol : (volume : Measure (Fin 0 → ℝ))
      = Measure.dirac (0 : Fin 0 → ℝ) := Measure.volume_pi_eq_dirac _
  rw [hvol, lintegral_dirac' _ hf, lintegral_dirac' _ hg, lintegral_dirac' _ hh]
  have harg : (1 - t) • (0 : Fin 0 → ℝ) + t • (0 : Fin 0 → ℝ)
      = (0 : Fin 0 → ℝ) := Subsingleton.elim _ _
  have hCe := hfgh (0 : Fin 0 → ℝ) (0 : Fin 0 → ℝ)
  rwa [harg] at hCe

theorem pl_fin : ∀ n : ℕ, PLProp (Fin n → ℝ) volume
  | 0 => pl_fin_zero
  | n + 1 => by
    have hmeas : MeasurePreserving
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
        volume (volume.prod volume) :=
      measurePreserving_piFinSuccAbove _ 0
    have hcombo : ∀ (a b : ℝ) (x y : Fin (n + 1) → ℝ),
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 (a • x + b • y)
          = a • MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 x
            + b • MeasurableEquiv.piFinSuccAbove
              (fun _ : Fin (n + 1) => ℝ) 0 y := by
      intro a b x y
      simp only [MeasurableEquiv.piFinSuccAbove_apply]
      have hsymm : ∀ z : Fin (n + 1) → ℝ,
          (Fin.insertNthEquiv (fun _ : Fin (n + 1) => ℝ) 0).symm z
            = (z 0, Fin.removeNth 0 z) := fun z => rfl
      simp only [hsymm]
      rw [Prod.smul_mk, Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq]
      constructor
      · simp only [Pi.add_apply, Pi.smul_apply]
      · funext j
        simp only [Fin.removeNth_apply, Pi.add_apply, Pi.smul_apply]
    exact pl_map (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0)
      hmeas hcombo (pl_prod pl_one_dim (pl_fin n))

end MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted
end

end Prekopa

section Compare

open MeasureTheory MathlibExt.MeasureTheory.Integral.PrekopaLeindlerWanted
open scoped ENNReal

namespace Sigma5

variable {s n : ℕ}

theorem lintegral_replace (L : (Fin s → ℝ) →ₗ[ℝ] ℝ)
    (F : (Fin s → ℝ) → ℝ≥0∞) (hF : Measurable F)
    (he : ∀ x, F (-x) = F x) (lc : LC F) (f : ℝ → ℝ≥0∞)
    (fm : Measurable f) (hf1 : ∀ t, f t ≤ 1) (hf : (∫⁻ t, f t) ≤ 2) :
    (∫⁻ x, f (L x) * F x) ≤ ∫⁻ x, window (L x) * F x := by
  by_cases h0 : ∀ x, L x = 0
  · apply lintegral_mono
    intro x
    exact mul_le_mul_left (by simpa [window, h0] using hf1 0) _
  push Not at h0
  obtain ⟨y, hy⟩ := h0
  let v := (L y)⁻¹ • y
  have hv : L v = 1 := by simp [v, hy]
  have hL := L.continuous_of_finiteDimensional.measurable
  let g := fun (t : ℝ) (x : Fin s → ℝ) => F (x + (t - L x) • v) * window (L x)
  have mg (t) : Measurable (g t) := by unfold g; fun_prop
  have hlog : LC (slice L v F) := by
    intro a ha hb t u
    refine pl_fin s ha hb (mg t) (mg u) (mg ((1-a)*t + a*u)) ?_
    intro x y
    rw [ENNReal.mul_rpow_of_nonneg _ _ (sub_nonneg.mpr hb.le),
        ENNReal.mul_rpow_of_nonneg _ _ ha.le, mul_mul_mul_comm]
    simp only [map_add, map_smul, smul_eq_mul]
    refine mul_le_mul' ?_ (lc_hard a ha hb (L x) (L y))
    refine (lc a ha hb _ _).trans_eq ?_
    congr 1
    module
  have heven (t) : slice L v F (-t) = slice L v F t := by
    unfold slice
    refine (lintegral_neg_eq_self (g (-t)) (μ := (volume : Measure (Fin s → ℝ)))).symm.trans ?_
    apply lintegral_congr
    intro x
    simp only [g, map_neg, window, abs_neg, neg_sub_neg, ← neg_sub t (L x),
      neg_smul, ← neg_add, he]
  have h := lintegral_center_dominance f window (slice L v F) fm measurable_window
    (measurable_slice L v F hF) (fun _ => rfl) hf1 (lintegral_window ▸ hf)
    (mono_abs_of_even_logconcave _ hlog heven)
  rw [lintegral_slice L v hv F hF f fm, lintegral_slice L v hv F hF window measurable_window,
    lintegral_window] at h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h

end Sigma5

end Compare

section Product

/-!
Replace the soft factors one at a time. The remaining product is even and
log-concave at every step, including when some factors are already windows.
-/

open MeasureTheory
open scoped ENNReal

namespace Sigma5

theorem prod_replace {n s : ℕ} (L : Fin n → (Fin s → ℝ) →ₗ[ℝ] ℝ)
    (c r : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hsoft : ∀ i, (∫⁻ t, soft (c i) (r i) t) ≤ 2) :
    (∫⁻ x, ∏ i, soft (c i) (r i) (L i x)) ≤ volume {x | ∀ i, |L i x| < 1} := by
  let g (J : Finset (Fin n)) (i : Fin n) :=
    if i ∈ J then fun x => window (L i x)
    else fun x => soft (c i) (r i) (L i x)
  have gm (J i) : Measurable (g J i) := by
    have hL := (L i).continuous_of_finiteDimensional.measurable
    unfold g
    split
    · exact measurable_window.comp hL
    · exact (soft_measurable _ _).comp hL
  have ge (J i x) : g J i (-x) = g J i x := by
    unfold g
    split <;> simp [window, soft_neg]
  have gl (J i) : LC (g J i) := by
    unfold g
    split
    · exact lc_hard.comp (L i)
    · exact (lc_soft (hc i) (r i)).comp (L i)
  have bound (J : Finset (Fin n)) :
      (∫⁻ x, ∏ i, soft (c i) (r i) (L i x)) ≤ ∫⁻ x, ∏ i, g J i x := by
    induction J using Finset.induction_on with
    | empty => simp [g]
    | @insert i J hi ih =>
      apply ih.trans
      let t := Finset.univ.erase i
      let F := fun x => ∏ j ∈ t, g J j x
      have hF : Measurable F := Finset.measurable_prod t (fun j _ => gm J j)
      have he (x) : F (-x) = F x :=
        Finset.prod_congr rfl (fun j _ => ge J j x)
      have hl : LC F := by
        have hprod : F = fun x => ∏ j : t, g J j x := by
          funext x
          exact (Finset.prod_attach t (fun j => g J j x)).symm
        rw [hprod]
        exact LC.prod (f := fun j : t => g J j) (fun j => gl J j)
      have before (x) : (∏ j, g J j x) = soft (c i) (r i) (L i x) * F x := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          show g J i x = soft (c i) (r i) (L i x) by simp [g, hi]]
      have after (x) : (∏ j, g (insert i J) j x) = window (L i x) * F x := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          show g (insert i J) i x = window (L i x) by simp [g]]
        congr 1
        refine Finset.prod_congr rfl ?_
        intro j hj
        simp [g, (Finset.mem_erase.mp hj).1]
      simp_rw [before, after]
      exact lintegral_replace (L i) F hF he hl _ (soft_measurable _ _)
        (soft_le_one _ _) (hsoft i)
  refine (bound Finset.univ).trans (le_trans ?_ (lintegral_indicator_one_le _))
  apply lintegral_mono
  intro x
  by_cases hx : ∀ i, |L i x| < 1
  · simp [Set.indicator, g, window, hx]
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    change (∏ j, g Finset.univ j x) ≤ _
    rw [Finset.prod_eq_zero (f := fun j => g Finset.univ j x) (Finset.mem_univ i)
      (by simp [g, window, hi])]
    exact zero_le

end Sigma5

end Product

section LogVolume

/-!
# A direct logarithmic bound for the volume of the section

The estimate on the weighted logarithms combines with the coordinate
losses and the Jacobian bound to give a strict inequality for the integral.
-/

namespace Sigma5

open MeasureTheory
open scoped ENNReal

theorem numeric_bound {n s : ℕ} {δ z : ℝ} {loss : Fin n → ℝ}
    (a R D : ℝ) (w lam : Fin n → ℝ) (ha : 0 < a) (hw : ∀ i, 0 < w i)
    (hR : 0 < R) (hD : 0 < D) (trace : ∑ i, lam i = s)
    (hminor : (∑ i, (1 - lam i) * Real.log (w i)) ≤ Real.log R)
    (jacobian : a ^ (2 * s) * R ≤ δ ^ 2 * D)
    (localCost : ∀ i, 2 * loss i ≤
      lam i * (1 + 2 * Real.log a - Real.log 4 - 2 * Real.log z - Real.log (w i)))
    (slack : D < 4 ^ s * ∏ i, w i) (hd : 0 < δ) (hz : 0 < z) :
    z ^ s < δ * Real.exp ((s : ℝ) / 2 - ∑ i, loss i) := by
  simp only [sub_mul, one_mul, Finset.sum_sub_distrib] at hminor
  have cost : 2 * (∑ i, loss i) ≤
      (s : ℝ) * (1 + 2 * Real.log a - Real.log 4 - 2 * Real.log z) -
        ∑ i, lam i * Real.log (w i) := by
    rw [← trace, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← mul_sub]
    exact localCost i
  have jac := Real.log_le_log (mul_pos (pow_pos ha _) hR) jacobian
  rw [Real.log_mul (pow_pos ha _).ne' hR.ne',
    Real.log_mul (pow_pos hd _).ne' hD.ne', Real.log_pow, Real.log_pow] at jac
  push_cast at jac
  have prod_pos : 0 < ∏ i, w i := Finset.prod_pos fun i _ => hw i
  have hs := Real.log_lt_log hD slack
  rw [Real.log_mul (pow_pos (by norm_num : (0 : ℝ) < 4) _).ne' prod_pos.ne', Real.log_pow,
    Real.log_prod (fun i _ => (hw i).ne')] at hs
  apply (Real.log_lt_log_iff (pow_pos hz _) (mul_pos hd (Real.exp_pos _))).mp
  rw [Real.log_pow, Real.log_mul hd.ne' (Real.exp_pos _).ne', Real.log_exp]
  linarith only [hminor, cost, jac, hs]

variable {s n : ℕ}

set_option maxHeartbeats 800000 in
theorem section_of_bound (L : Fin n → (Fin s → ℝ) →ₗ[ℝ] ℝ)
    (T : (Fin s → ℝ) ≃ₗ[ℝ] (Fin s → ℝ)) (c r loss : Fin n → ℝ)
    (hc : ∀ i, 0 ≤ c i)
    (hsoft : ∀ i, (∫⁻ t, soft (c i) (r i) t) ≤ 2)
    (hcost : ∀ i, ScalarBound (c i) (r i)
      (varianceOf ((L i).comp T.toLinearMap)) (loss i))
    (hnum : normConst ^ s < jac T * Real.exp ((s : ℝ) / 2 - ∑ i, loss i)) :
    1 < volume {x | ∀ i, |L i x| < 1} := by
  let f (x : Fin s → ℝ) := ∏ i, soft (c i) (r i) (L i x)
  have mf : Measurable f := Finset.measurable_prod _ fun i _ =>
    (soft_measurable _ _).comp (L i).continuous_of_finiteDimensional.measurable
  have h : ENNReal.ofReal (Real.exp ((s:ℝ)/2 - ∑ i, loss i)) ≤
      ENNReal.ofReal (normConst ^ s) * ∫⁻ x, f (T x) :=
    weighted_integral (fun i => (L i).comp T.toLinearMap) c r loss hcost
  have hgt : ENNReal.ofReal (normConst ^ s) <
      ENNReal.ofReal (normConst ^ s) * ∫⁻ x, f x := by
    rw [lintegral_linear_change T f mf, ← mul_assoc, mul_comm (ENNReal.ofReal (normConst ^ s)),
      mul_assoc]
    have hpos := jac_pos T
    have hlt := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hpos (Real.exp_pos _))).2 hnum
    rw [ENNReal.ofReal_mul hpos.le] at hlt
    exact hlt.trans_le (mul_le_mul' le_rfl h)
  apply lt_of_lt_of_le _ (prod_replace L c r hc hsoft)
  by_contra! hsmall
  have hle : (∫⁻ x, f x) ≤ 1 := hsmall
  exact hgt.not_ge ((mul_le_mul' le_rfl hle).trans_eq (mul_one _))

end Sigma5

end LogVolume

section ChartVolume

/-! The matrix change of variables gives each coordinate variance
equal to the squared scaling factor times its leverage. -/

open MeasureTheory

namespace Sigma5

theorem chart_volume {n p q s : ℕ} {data : Data n p q} (C : Chart data s)
    (U : Matrix (Fin n) (Fin s) ℤ) (hU : ∀ i k, C.U i k = U i k)
    (S : Matrix (Fin s) (Fin s) ℝ) (hS : S.det ≠ 0) (a : ℝ) (ha : 0 < a)
    (c r loss : Fin n → ℝ) (hc : ∀ i, 0 < c i) (mass : ∀ i, MassCert (c i) (r i))
    (hcost : ∀ i, ScalarBound (c i) (r i) (a^2 * leverage (U.map Int.cast * S) i) (loss i))
    (hnum : normConst ^ s < |(a • S).det| * Real.exp ((s : ℝ)/2 - ∑ i, loss i)) :
    1 < volume C.region := by
  let A := a • S
  have hinv : A.det ≠ 0 := by
    unfold A
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ ha.ne') hS
  let T := A.toLinearEquiv' (A.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hinv))
  let L (i : Fin n) : (Fin s → ℝ) →ₗ[ℝ] ℝ :=
    (LinearMap.proj i).comp (Matrix.toLin' (Matrix.of (fun i k => (C.U i k : ℝ))))
  have hj : jac T = |A.det| := by
    change |(Matrix.toLin' A).det| = _
    rw [LinearMap.det_toLin']
  have hv (i : Fin n) : varianceOf ((L i).comp T.toLinearMap) =
      a^2 * leverage (U.map Int.cast * S) i := by
    unfold varianceOf leverage
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change (L i (Matrix.toLin' A (Pi.single j 1)))^2 = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_single_one, ← mul_pow]
    change (∑ k, (C.U i k : ℝ) * A k j)^2 = _
    simp only [hU, A, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.map_apply,
      Finset.mul_sum, mul_left_comm a]
  refine section_of_bound L T c r loss (fun i => (hc i).le)
    (fun i => (mass i).bound (hc i)) ?_ ?_
  · intro i
    rw [hv i]
    exact hcost i
  · rw [hj]
    exact hnum

end Sigma5

end ChartVolume

section Geometry

/-! The integer basis and both orthonormal frames below are constructed by
the proof. No such matrices are provided by the external calculation. -/

namespace Sigma5
open Matrix

variable {n p q m b r s : ℕ}

private theorem density_bound (S : Matrix (Fin s) (Fin s) ℝ)
    (a G g D : ℝ) (hg : 0 < g) (hG : g ≤ G) (hd : 0 < D)
    (h : S.det ^ 2 * g = 1) :
    a ^ (2*s) * (D/G) ≤ |(a • S).det| ^ 2 * D := by
  have hG0 := hg.trans_le hG
  have aux : D/G ≤ S.det^2 * D := by
    rw [div_le_iff₀ hG0, mul_right_comm]
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hG (sq_nonneg S.det)) hd.le)
    rw [h, one_mul]
  rw [det_smul, Fintype.card_fin, sq_abs, mul_pow,
      mul_comm 2 s, pow_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left aux (sq_nonneg _)

set_option maxHeartbeats 800000 in
private theorem via_chart (I : SparseInput n p q m b) (E : Matrix (Fin r) (Fin n) ℤ)
    (hr : r ≤ m) (hn : n = s + r)
    (U : Matrix (Fin n) (Fin s) ℤ) (C : Chart I.data s) (hU : ∀ i k, C.U i k = U i k)
    (hk : E * U = 0)
    (hspan : ∃ F : Matrix (Fin m) (Fin r) ℝ, I.B.map Int.cast = F * E.map Int.cast)
    (hu : 0 < ((U.map Int.cast)ᵀ * U.map Int.cast : Matrix _ _ ℝ).det)
    (hg : ((U.map Int.cast)ᵀ * U.map Int.cast : Matrix _ _ ℝ).det ≤
      (E.map Int.cast * (E.map Int.cast)ᵀ : Matrix _ _ ℝ).det)
    (hd : (E.map Int.cast * diagonal I.w * (E.map Int.cast)ᵀ).det ≤ ∏ i, I.d i) :
    Noninjective := by
  let M : Matrix (Fin n) (Fin s) ℝ := U.map Int.cast
  let A : Matrix (Fin r) (Fin n) ℝ := E.map Int.cast
  let G := (A * Aᵀ).det
  have hG : 0 < G := hu.trans_le hg
  obtain ⟨S, hX, hS⟩ := whiten M hu
  let X := M * S
  have hAX : A * X = 0 := by
    unfold X
    rw [← Matrix.mul_assoc, show A * M = 0 from real_kernel E U hk, Matrix.zero_mul]
  have hBX : (I.B.map Int.cast : Matrix (Fin m) (Fin n) ℝ) * X = 0 := by
    obtain ⟨F,hF⟩ := hspan
    rw [hF, Matrix.mul_assoc, show E.map (Int.cast : ℤ → ℝ) * X = 0 from hAX, Matrix.mul_zero]
  have hlog := projected_log X A I.w (∏ i, I.d i) hn hX hAX I.hw hG hd
  let T := I.tab
  let loss (i : Fin n) := leverage X i / T.L (I.bin i) * T.loss (I.bin i)
  have control (i : Fin n) := T.scaled (I.bin i) (leverage X i)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (I.col_bound X hX hBX i)

  have ns : S.det ≠ 0 := by intro h; simp [h] at hS
  have pos : 0 < |(T.a • S).det| := by
    rw [det_smul]
    exact abs_pos.mpr (mul_ne_zero (pow_ne_zero _ T.ha.ne') ns)
  have hnum := numeric_bound (s := s) (loss := loss) T.a ((∏ i, I.d i) / G)
    (∏ i, I.d i) I.w (leverage X) T.ha I.hw (div_pos I.hprod hG) I.hprod
    (leverage_trace X hX) hlog
    (density_bound S T.a G _ _ hu hg I.hprod hS)
    (fun i => (control i).2) (I.slack (by omega)) pos normConst_pos
  exact C.noninjective (chart_volume C U hU S ns T.a T.ha (fun i => T.c (I.bin i))
    (fun i => T.r (I.bin i)) loss (fun i => T.hc _) (fun i => T.mass _)
    (fun i => (control i).1) hnum)

/-- Only the sparse finite checks remain as input. -/
theorem sparse_noninjective (I : SparseInput n p q m b) : Noninjective := by
  obtain ⟨r, hr, E, he, hspan, hd⟩ := extract_rows I.B I.w I.d I.hw I.hd I.residual
  obtain ⟨s, hn, U, P, hk, _, hp, hv⟩ := exists_kernel_chart E he.ne'
  obtain ⟨hu, hg⟩ := gram_compare_of_inverse E U P hk hp hv
  obtain ⟨C, hU⟩ := chart_of_inverse I.data I.B I.covered E U P hk hv hspan
  exact via_chart I E hr hn U C hU hk hspan hu hg hd

end Sigma5

end Geometry

namespace Sigma5

variable {n p q m b : ℕ}

theorem not_injective (checked : Nonempty (SparseInput n p q m b)) :
    ¬ Function.Injective (fun x : {x : ℕ // 0 < x} => ∑ d ∈ x.val.divisors, d ^ 5) := by
  obtain ⟨I⟩ := checked
  exact sparse_noninjective I

theorem collision (checked : Nonempty (SparseInput n p q m b)) :
    ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ≠ y ∧
      (∑ d ∈ x.divisors, d ^ 5) = ∑ d ∈ y.divisors, d ^ 5 := by
  have h := not_injective checked
  unfold Function.Injective at h
  push Not at h
  obtain ⟨x, y, he, hne⟩ := h
  exact ⟨x.val, y.val, x.property, y.property, fun e => hne (Subtype.ext e), he⟩

end Sigma5

#print axioms Sigma5.not_injective
#print axioms Sigma5.collision
