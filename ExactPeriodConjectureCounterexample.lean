import Mathlib.LinearAlgebra.Projectivization.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.NumberTheory.ArithmeticFunction
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A counterexample to the exact-period count conjecture

Benedetto, Ingram, Jones, Manes, Silverman, Tucker, *Current trends and open
problems in arithmetic dynamics*, Bull. AMS 56 (2019), Conjecture 6.1.

The genuine projective morphism is
  [X:Y:Z] ↦ [X²:Y²:Z²+XZ].

The projective space below is Mathlib's quotient of nonzero vectors by
nonzero scalars. The normalized coordinates give three disjoint charts.
-/

open Polynomial
open scoped LinearAlgebra.Projectivization BigOperators
noncomputable section
namespace ExactPeriodCounterexample

open Classical
attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K]

abbrev Plane (K : Type*) [Field K] := Projectivization K (Fin 3 → K)

def quad (x : Fin 3 → K) : Fin 3 → K :=
  ![x 0 ^ 2, x 1 ^ 2, x 2 ^ 2 + x 0 * x 2]

theorem quad_ne_zero (x : Fin 3 → K) (hx : x ≠ 0) : quad x ≠ 0 := by
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [quad] at h0 h1 h2
  have hz : x 2 = 0 := by simpa [h0] using h2
  apply hx
  funext i
  fin_cases i <;> assumption

theorem quad_homogeneous (t : K) (x : Fin 3 → K) :
    quad (t • x) = t^2 • quad x := by
  funext i
  fin_cases i <;> simp [quad, Pi.smul_apply, smul_eq_mul] <;> ring

/-- The coordinate forms are homogeneous polynomials of degree two. -/
def forms (K : Type*) [Field K] : Fin 3 → MvPolynomial (Fin 3) K :=
  ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 1 ^ 2,
    MvPolynomial.X 2 ^ 2 + MvPolynomial.X 0 * MvPolynomial.X 2]

theorem forms_degree_two (i : Fin 3) : (forms K i).IsHomogeneous 2 := by
  fin_cases i
  · exact MvPolynomial.isHomogeneous_X_pow 0 2
  · exact MvPolynomial.isHomogeneous_X_pow 1 2
  · exact (MvPolynomial.isHomogeneous_X_pow 2 2).add
      ((MvPolynomial.isHomogeneous_X _ 0).mul (MvPolynomial.isHomogeneous_X _ 2))

theorem forms_evaluate (x : Fin 3 → K) (i : Fin 3) :
    MvPolynomial.eval x (forms K i) = quad x i := by
  fin_cases i <;> simp [forms, quad]

theorem forms_no_common_zero (x : Fin 3 → K)
    (h : ∀ i, MvPolynomial.eval x (forms K i) = 0) : x = 0 := by
  by_contra hx
  apply quad_ne_zero x hx
  funext i
  rw [← forms_evaluate]
  exact h i

def projectiveMap : Plane K → Plane K :=
  Projectivization.lift
    (fun x => Projectivization.mk K (quad x.val) (quad_ne_zero _ x.property))
    (by
      intro a b t h
      apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
      exact ⟨t^2, by rw [show a.val = t • b.val from h]; exact (quad_homogeneous t b.val).symm⟩)

theorem projectiveMap_mk (x : Fin 3 → K) (hx : x ≠ 0) :
    projectiveMap (Projectivization.mk K x hx) =
      Projectivization.mk K (quad x) (quad_ne_zero x hx) := rfl

/- The three chart types stand for [1:a:b], [0:1:b], and [0:0:1]. -/
abbrev Chart (K : Type*) := (K × K) ⊕ (K ⊕ Unit)

def chartRep : Chart K → Fin 3 → K
  | .inl (a,b) => ![1,a,b]
  | .inr (.inl b) => ![0,1,b]
  | .inr (.inr _) => ![0,0,1]

theorem chartRep_ne_zero (c : Chart K) : chartRep c ≠ 0 := by
  intro h
  rcases c with c | (c | c)
  · have h0 := congrFun h 0
    rcases c with ⟨a,b⟩
    simp [chartRep] at h0
  · have h1 := congrFun h 1
    simp [chartRep] at h1
  · have h2 := congrFun h 2
    simp [chartRep] at h2

def chartPoint (c : Chart K) : Plane K :=
  Projectivization.mk K (chartRep c) (chartRep_ne_zero c)

theorem chartPoint_injective : Function.Injective (chartPoint : Chart K → Plane K) := by
  intro c d h
  obtain ⟨t,ht⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp h
  have ht0 : t ≠ 0 := by
    intro hz
    apply chartRep_ne_zero c
    simpa [hz] using ht.symm
  rcases c with c | (c | c) <;> rcases d with d | (d | d)
  all_goals
    have h0 := congrFun ht 0
    have h1 := congrFun ht 1
    have h2 := congrFun ht 2
    simp [chartRep, Pi.smul_apply, smul_eq_mul, ht0] at h0 h1 h2
  · have h : t = 1 := h0
    subst t
    simp_all [Prod.ext_iff]
  · have h : t = 1 := h1
    subst t
    simpa using h2.symm
  · congr

theorem chartPoint_surjective : Function.Surjective (chartPoint : Chart K → Plane K) := by
  intro p
  induction p using Projectivization.ind with
  | h x hx =>
    by_cases h0 : x 0 = 0
    · by_cases h1 : x 1 = 0
      · have h2 : x 2 ≠ 0 := by
          intro hz
          apply hx
          funext i
          fin_cases i <;> assumption
        refine ⟨.inr (.inr ()), (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ?_⟩
        refine ⟨(x 2)⁻¹, ?_⟩
        funext i
        fin_cases i <;> simp [chartRep, Pi.smul_apply, smul_eq_mul, h0, h1, h2]
      · refine ⟨.inr (.inl (x 2 / x 1)), (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ?_⟩
        refine ⟨(x 1)⁻¹, ?_⟩
        funext i
        fin_cases i <;> simp [chartRep, Pi.smul_apply, smul_eq_mul, h0, h1, div_eq_mul_inv, mul_comm]
    · refine ⟨.inl (x 1 / x 0, x 2 / x 0), (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr ?_⟩
      refine ⟨(x 0)⁻¹, ?_⟩
      funext i
      fin_cases i <;> simp [chartRep, Pi.smul_apply, smul_eq_mul, h0, div_eq_mul_inv] <;> ring

def chartStep : Chart K → Chart K
  | .inl (a,b) => .inl (a^2,b^2+b)
  | .inr (.inl b) => .inr (.inl (b^2))
  | .inr (.inr _) => .inr (.inr ())

theorem chart_conjugacy (c : Chart K) :
    projectiveMap (chartPoint c) = chartPoint (chartStep c) := by
  unfold chartPoint
  rw [projectiveMap_mk]
  apply (Projectivization.mk_eq_mk_iff' K _ _ _ _).mpr
  refine ⟨1, ?_⟩
  rcases c with ⟨a,b⟩ | (b | ⟨⟩)
  all_goals
    funext i
    fin_cases i <;> simp [chartStep, chartRep, quad, Pi.smul_apply, smul_eq_mul]

/-- The account's shared exponent reduction, valid for every monoid. -/
theorem account_pow_reduce {M : Type*} [Monoid M] (a : M) (m n : ℕ)
    (ha : a^m = 1) : a^n = a^(n%m) := by
  calc
    a^n = a^(n%m + m*(n/m)) := congrArg (fun k : ℕ => a^k) (Nat.mod_add_div n m).symm
    _ = a^(n%m) := by rw [pow_add, pow_mul, ha, one_pow, mul_one]

/-- The power-coordinate recurrence from the account's earlier orbit theorem. -/
theorem account_square_step {M : Type*} [Monoid M] (a : M) (n : ℕ) :
    a^((2:ℕ)^(n+1)) = (a^((2:ℕ)^n))^2 := by
  rw [pow_succ, pow_mul]

/- The parabolic polynomial h(z)=z²+z and its iterates. -/
def hIter (K : Type*) [Field K] : ℕ → K[X]
  | 0 => X
  | n+1 => (hIter K n)^2 + hIter K n

theorem degree_hIter (n : ℕ) : (hIter K n).natDegree = 2^n := by
  induction n with
  | zero => simp [hIter]
  | succ n ih =>
    have hlt : (hIter K n).natDegree < ((hIter K n)^2).natDegree := by
      rw [natDegree_pow, ih]
      have hpos : 0 < (2:ℕ)^n := pow_pos (by decide) _
      omega
    rw [hIter, natDegree_add_eq_left_of_natDegree_lt hlt, natDegree_pow, ih, pow_succ]
    omega

def factorR (K : Type*) [Field K] : ℕ → K[X]
  | 0 => 0
  | n+1 => factorR K n + (1 + X*factorR K n)^2

/-- The parabolic direction consumes at least one additional multiplicity. -/
theorem parabolic_factor (n : ℕ) :
    hIter K n = X + X^2 * factorR K n := by
  induction n with
  | zero => simp [hIter, factorR]
  | succ n ih =>
    rw [hIter, factorR, ih]
    ring

theorem factorR_eval_zero (n : ℕ) : (factorR K n).eval 0 = (n : K) := by
  induction n with
  | zero => simp [factorR]
  | succ n ih => simp [factorR, ih, Nat.cast_succ]

private theorem two_pow_gt_one {n : ℕ} (hn : 0 < n) : 1 < (2:ℕ)^n :=
  one_lt_pow₀ (by decide) (Nat.ne_of_gt hn)

theorem degree_factorR {n : ℕ} (hn : 0 < n) :
    (factorR K n).natDegree = 2^n - 2 := by
  have hlt : (X : K[X]).natDegree < (hIter K n).natDegree := by
    rw [natDegree_X, degree_hIter]
    exact two_pow_gt_one hn
  have hd : (hIter K n - X).natDegree = 2^n := by
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, degree_hIter]
  have hf : hIter K n - X = X^2 * factorR K n := by
    rw [parabolic_factor]
    ring
  rw [hf] at hd
  have hr : factorR K n ≠ 0 := by
    intro hz
    simp [hz] at hd
    exact (pow_ne_zero n (by decide : (2:ℕ) ≠ 0)) hd.symm
  rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hr, natDegree_pow, natDegree_X] at hd
  omega

theorem factorR_ne_zero {n : ℕ} (hn : 0 < n) : factorR K n ≠ 0 := by
  intro hz
  have h := parabolic_factor (K:=K) n
  rw [hz, mul_zero, add_zero] at h
  have hd := congrArg Polynomial.natDegree h
  rw [degree_hIter, natDegree_X] at hd
  exact (ne_of_gt (two_pow_gt_one hn)) hd

theorem iterate_chart (n : ℕ) (c : Chart K) :
    (projectiveMap^[n]) (chartPoint c) = chartPoint
      (match c with
        | .inl (a,b) => .inl (a^(2^n), (hIter K n).eval b)
        | .inr (.inl b) => .inr (.inl (b^(2^n)))
        | .inr (.inr _) => .inr (.inr ())) := by
  induction n with
  | zero => rcases c with ⟨a,b⟩ | (b | ⟨⟩) <;> simp [hIter]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, chart_conjugacy]
    rcases c with ⟨a,b⟩ | (b | ⟨⟩) <;> simp [chartStep, hIter, account_square_step]

def powerPoly (K : Type*) [Field K] (n : ℕ) : K[X] := X^(2^n) - X

theorem degree_powerPoly {n : ℕ} (hn : 0 < n) :
    (powerPoly K n).natDegree = 2^n := by
  have hlt : (X : K[X]).natDegree < ((X : K[X])^(2^n)).natDegree := by
    simp [natDegree_pow, two_pow_gt_one hn]
  rw [powerPoly, natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_pow, natDegree_X, mul_one]

theorem powerPoly_ne_zero {n : ℕ} (hn : 0 < n) : powerPoly K n ≠ 0 := by
  intro h
  have hd := degree_powerPoly (K:=K) hn
  simp [h] at hd
  exact (pow_ne_zero n (by decide : (2:ℕ) ≠ 0)) hd.symm

def powerPoints (K : Type*) [Field K] (n : ℕ) : Finset K :=
  (powerPoly K n).roots.toFinset

def parabolicPoints (K : Type*) [Field K] (n : ℕ) : Finset K :=
  insert 0 (factorR K n).roots.toFinset

theorem mem_powerPoints {n : ℕ} (hn : 0 < n) (x : K) :
    x ∈ powerPoints K n ↔ x^(2^n) = x := by
  classical
  rw [powerPoints, Multiset.mem_toFinset, Polynomial.mem_roots (powerPoly_ne_zero hn)]
  simp [Polynomial.IsRoot, powerPoly, sub_eq_zero]

theorem mem_parabolicPoints {n : ℕ} (hn : 0 < n) (x : K) :
    x ∈ parabolicPoints K n ↔ (hIter K n).eval x = x := by
  classical
  rw [parabolic_factor]
  simp [parabolicPoints, factorR_ne_zero hn, Polynomial.IsRoot, add_eq_left, mul_eq_zero]

/-- All nonzero power-fixed points lie in a single exponent residue cover.
    This is the same finite cyclic-cover argument used in the earlier account
    proof of Silverman's orbit-length conjecture. -/
theorem power_card [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    (powerPoints K n).card ≤ 2^n := by
  let m := (2:ℕ)^n-1
  have hm : 0 < m := by dsimp [m]; have h := two_pow_gt_one hn; omega
  have hm1 : m+1 = 2^n := by dsimp [m]; have h := two_pow_gt_one hn; omega
  letI : NeZero m := ⟨ne_of_gt hm⟩
  letI : NeZero (m : K) := ⟨by exact_mod_cast (ne_of_gt hm : m ≠ 0)⟩
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot K m
  let S : Finset K := insert 0 ((Finset.range m).image (fun k => ζ^k))
  have hsub : powerPoints K n ⊆ S := by
    intro x hx
    by_cases hx0 : x=0
    · simp [S,hx0]
    · have he := (mem_powerPoints hn x).mp hx
      rw [← hm1, pow_succ] at he
      have ht : x^m = 1 := by
        apply (mul_right_cancel₀ hx0)
        simpa using he
      obtain ⟨k,_,hk⟩ := hζ.eq_pow_of_pow_eq_one ht
      have hr := account_pow_reduce ζ m k hζ.pow_eq_one
      exact Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨k%m, Finset.mem_range.mpr (Nat.mod_lt _ hm), hr.symm.trans hk⟩)
  calc
    _ ≤ S.card := Finset.card_le_card hsub
    _ ≤ ((Finset.range m).image (fun k => ζ^k)).card + 1 :=
      Finset.card_insert_le _ _
    _ ≤ m+1 := Nat.add_le_add_right (Finset.card_image_le.trans (by simp)) _
    _ = _ := hm1

theorem parabolic_card {n : ℕ} (hn : 0 < n) : (parabolicPoints K n).card ≤ 2^n-1 := by
  calc
    _ ≤ (factorR K n).roots.toFinset.card + 1 := Finset.card_insert_le _ _
    _ ≤ (factorR K n).natDegree + 1 :=
      Nat.add_le_add_right ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' _)) _
    _ = _ := by rw [degree_factorR hn]; have h := two_pow_gt_one hn; omega

def fixedCharts (K : Type*) [Field K] (n : ℕ) : Finset (Chart K) :=
  ((powerPoints K n).product (parabolicPoints K n)).disjSum
    ((powerPoints K n).disjSum {()})

def fixedPoints (K : Type*) [Field K] (n : ℕ) : Finset (Plane K) :=
  (fixedCharts K n).map ⟨chartPoint, chartPoint_injective⟩

theorem fixedPoints_card_eq (n : ℕ) :
    (fixedPoints K n).card =
      (powerPoints K n).card * (parabolicPoints K n).card + (powerPoints K n).card + 1 := by
  simp [fixedPoints, fixedCharts, Finset.card_disjSum, add_assoc]

theorem mem_fixedPoints {n : ℕ} (hn : 0 < n) (p : Plane K) :
    p ∈ fixedPoints K n ↔ (projectiveMap^[n]) p = p := by
  classical
  obtain ⟨c,rfl⟩ := chartPoint_surjective p
  rw [fixedPoints, iterate_chart]
  have hinj := chartPoint_injective (K:=K)
  rw [show chartPoint c ∈
      (fixedCharts K n).map ⟨chartPoint,hinj⟩ ↔ c ∈ fixedCharts K n from
        Finset.mem_map_mk _ hinj]
  rw [hinj.eq_iff]
  rcases c with ⟨a,b⟩ | (b | ⟨⟩) <;>
    simp [fixedCharts, mem_powerPoints hn, mem_parabolicPoints hn, Prod.ext_iff]

theorem fixed_card_bound [IsAlgClosed K] [CharZero K] {n : ℕ} (hn : 0 < n) :
    (fixedPoints K n).card ≤ (2^n)^2 + 1 := by
  rw [fixedPoints_card_eq]
  have hp := power_card (K:=K) hn
  have hb := parabolic_card (K:=K) hn
  have hD : 1 ≤ (2:ℕ)^n := by have h := two_pow_gt_one hn; omega
  calc
    _ ≤ (2^n)*(2^n-1) + (2^n) + 1 :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul hp hb) hp) 1
    _ = _ := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one]
      have hmul : 2^n ≤ (2^n)*(2^n) := by
        simpa using Nat.mul_le_mul_left ((2:ℕ)^n) hD
      rw [pow_two]
      omega

theorem powerPoints_one : powerPoints K 1 = {0,1} := by
  classical
  ext x
  rw [mem_powerPoints (by decide : 0 < 1)]
  simp only [pow_one, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    have h' : x*(x-1)=0 := by linear_combination h
    rcases mul_eq_zero.mp h' with hh | hh
    · simp [hh]
    · simp [sub_eq_zero.mp hh]
  · rintro (rfl | rfl) <;> simp

theorem parabolicPoints_one : parabolicPoints K 1 = {0} := by
  classical
  ext x
  rw [mem_parabolicPoints (by decide : 0 < 1)]
  simp [hIter, add_eq_right]

theorem fixed_card_one : (fixedPoints K 1).card = 5 := by
  classical
  rw [fixedPoints_card_eq, powerPoints_one, parabolicPoints_one]
  simp

def exactPoints (K : Type*) [Field K] (n : ℕ) : Finset (Plane K) :=
  fixedPoints K n \ fixedPoints K 1

theorem mem_exactPoints {p : ℕ} (hp : p.Prime) (x : Plane K) :
    x ∈ exactPoints K p ↔ Function.minimalPeriod projectiveMap x = p := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  simp only [exactPoints, Finset.mem_sdiff, mem_fixedPoints hp.pos,
    mem_fixedPoints (by decide : 0 < 1), Function.minimalPeriod_eq_prime_iff]
  rfl

theorem fixed_subset {n : ℕ} (hn : 0 < n) : fixedPoints K 1 ⊆ fixedPoints K n := by
  intro x hx
  apply (mem_fixedPoints hn x).mpr
  have hf : Function.IsFixedPt projectiveMap x := by
    simpa [Function.IsFixedPt] using (mem_fixedPoints (by decide : 0<1) x).mp hx
  exact hf.iterate n

theorem prime_exact_count_bound [IsAlgClosed K] [CharZero K] {p : ℕ} (hp : p.Prime) :
    (exactPoints K p).card ≤ (2^p)^2 - 4 := by
  rw [exactPoints, Finset.card_sdiff_of_subset (fixed_subset hp.pos), fixed_card_one]
  have hb := fixed_card_bound (K:=K) hp.pos
  omega

theorem exact_period_card_eq {p : ℕ} (hp : p.Prime) :
    Nat.card {x : Plane K // Function.minimalPeriod projectiveMap x = p} =
      (exactPoints K p).card := by
  let e : {x : Plane K // Function.minimalPeriod projectiveMap x = p} ≃
      ↥(exactPoints K p) :=
    Equiv.subtypeEquivRight (fun x => (mem_exactPoints hp x).symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The literal prediction of the published Conjecture 6.1, at N=d=2. -/
def publishedPrediction (n : ℕ) : ℤ :=
  ∑ m ∈ n.divisors, ArithmeticFunction.moebius (n/m) * ((2:ℤ)^m+1)^2

/-- The corresponding prediction using the correct fixed-point intersection
    number of a degree-two morphism of the projective plane. -/
def correctedPrediction (n : ℕ) : ℤ :=
  ∑ m ∈ n.divisors, ArithmeticFunction.moebius (n/m) *
    (1+(2:ℤ)^m+((2:ℤ)^m)^2)

theorem published_at_prime {p : ℕ} (hp : p.Prime) :
    publishedPrediction p = ((2:ℤ)^p+1)^2-9 := by
  rw [publishedPrediction, hp.divisors, Finset.sum_insert (by simp [hp.ne_one.symm]),
    Finset.sum_singleton]
  simp [Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp]
  ring

theorem corrected_at_prime {p : ℕ} (hp : p.Prime) :
    correctedPrediction p = ((2:ℤ)^p)^2 + (2:ℤ)^p-6 := by
  rw [correctedPrediction, hp.divisors, Finset.sum_insert (by simp [hp.ne_one.symm]),
    Finset.sum_singleton]
  simp [Nat.div_self hp.pos, ArithmeticFunction.moebius_apply_prime hp]
  ring

/-- The literal equality and its natural correction both fail for every prime
    period. This statement counts the exact-period points in projective space,
    not just the affine chart, and does not count multiplicities. -/
theorem wrong_for_every_prime [IsAlgClosed K] [CharZero K] {p : ℕ} (hp : p.Prime) :
    (Nat.card {x : Plane K // Function.minimalPeriod projectiveMap x = p} : ℤ) <
      publishedPrediction p ∧
    (Nat.card {x : Plane K // Function.minimalPeriod projectiveMap x = p} : ℤ) <
      correctedPrediction p := by
  rw [exact_period_card_eq hp, published_at_prime hp, corrected_at_prime hp]
  have hD : 4 ≤ (2:ℕ)^p := by
    have h := pow_le_pow_right' (by decide : (1:ℕ) ≤ 2) hp.two_le
    simpa using h
  have hD2 : 4 ≤ ((2:ℕ)^p)^2 := by
    nlinarith
  have hb := prime_exact_count_bound (K:=K) hp
  have hsum : (exactPoints K p).card + 4 ≤ ((2:ℕ)^p)^2 := by omega
  have hz : ((exactPoints K p).card : ℤ)+4 ≤ ((2:ℤ)^p)^2 := by exact_mod_cast hsum
  have hDz : 4 ≤ (2:ℤ)^p := by exact_mod_cast hD
  constructor <;> nlinarith

/-- A fixed rational quadratic morphism, evaluated on the actual geometric
    projective plane, violates the count at unbounded indices. -/
theorem arbitrarily_large_counterexample_periods (B : ℕ) :
    ∃ p ≥ B, p.Prime ∧
      (Nat.card {x : Plane (AlgebraicClosure ℚ) //
        Function.minimalPeriod projectiveMap x = p} : ℤ) < publishedPrediction p ∧
      (Nat.card {x : Plane (AlgebraicClosure ℚ) //
        Function.minimalPeriod projectiveMap x = p} : ℤ) < correctedPrediction p := by
  obtain ⟨p,hpB,hp⟩ := Nat.exists_infinite_primes B
  exact ⟨p,hpB,hp,wrong_for_every_prime hp⟩

/-- Counterexample periods occur arbitrarily far out in every reduced
    arithmetic progression. Dirichlet's classical theorem suffices. -/
theorem counterexamples_in_every_progression
    (q : ℕ) [NeZero q] (a : ℤ) (ha : IsCoprime a (q : ℤ)) (B : ℕ) :
    ∃ p > B, p.Prime ∧ (p : ℤ) ≡ a [ZMOD (q:ℤ)] ∧
      (Nat.card {x : Plane (AlgebraicClosure ℚ) //
        Function.minimalPeriod projectiveMap x = p} : ℤ) < publishedPrediction p ∧
      (Nat.card {x : Plane (AlgebraicClosure ℚ) //
        Function.minimalPeriod projectiveMap x = p} : ℤ) < correctedPrediction p := by
  obtain ⟨p,hpB,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq (q:=q) B ha
  exact ⟨p,hpB,hp,hmod,wrong_for_every_prime hp⟩

/-- The specialization of Conjecture 6.1 to the displayed quadratic map is
    false. Consequently the universal conjecture, with all degrees and
    dimensions as in the published statement, is false. -/
theorem published_conjecture_false :
    ¬ ∃ B : ℕ, ∀ n ≥ B,
      (Nat.card {x : Plane (AlgebraicClosure ℚ) //
        Function.minimalPeriod projectiveMap x = n} : ℤ) = publishedPrediction n := by
  rintro ⟨B,hB⟩
  obtain ⟨p,hpB,_,hp,_⟩ := arbitrarily_large_counterexample_periods B
  exact (ne_of_lt hp) (hB p hpB)

theorem corrected_conjecture_false :
    ¬ ∃ B : ℕ, ∀ n ≥ B,
      (Nat.card {x : Plane (AlgebraicClosure ℚ) //
        Function.minimalPeriod projectiveMap x = n} : ℤ) = correctedPrediction n := by
  rintro ⟨B,hB⟩
  obtain ⟨p,hpB,_,_,hp⟩ := arbitrarily_large_counterexample_periods B
  exact (ne_of_lt hp) (hB p hpB)

end ExactPeriodCounterexample
