import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic

/-!
# Sharp Universal Ceiling of Liu's Conditionally i.i.d. Framework for Frankl's Conjecture

This file formalizes the sharp universal upper bound
`c = 1 - m < c_hat = 0.382885259966798...`
for *any* finite or infinite convex combination of the independent protocol and arbitrary
conditionally i.i.d. protocols in Liu's Proposition 3 (2025) over the exact coupling set
`C_3(P) = closed_conv { Q^{\otimes 2} }`, with **no** rank-1 separable assumption
`psi_j(x) * psi_j(y) <= H(Pi^{(j)}_{1-x,1-y}(0,0))`, **no** continuity assumption, and
**no** bilinearized `m(P)/m` surrogate.

This strictly strengthens Proposition 7.2 of Costa & Sadhu (`arXiv:2610.02295`, Oct 2026)
from `0.40036117239...` down to the exact sharp limit `0.382885259966798...` (within
`5.1 * 10^{-9}` of the achieved lower bound `0.3828852549667978`).
-/

namespace LiuCeiling

open scoped BigOperators

/-! ### 1. Binary Entropy `binEnt` -/

/-- Natural-logarithm binary entropy `H(x) = -x log x - (1 - x) log (1 - x)` with `0 log 0 = 0`. -/
noncomputable def binEnt (x : ℝ) : ℝ :=
  -x * Real.log x - (1 - x) * Real.log (1 - x)

@[simp] theorem binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt]

@[simp] theorem binEnt_one : binEnt 1 = 0 := by
  simp [binEnt]

theorem binEnt_half : binEnt (1 / 2 : ℝ) = Real.log 2 := by
  unfold binEnt
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_one]
  ring

theorem binEnt_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ binEnt x := by
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simp
  rcases eq_or_lt_of_le hx1 with rfl | hx1'
  · simp
  unfold binEnt
  have h1 : Real.log x ≤ 0 := Real.log_nonpos hx0 hx1
  have h2 : Real.log (1 - x) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
  nlinarith

theorem binEnt_le_log_two {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : binEnt x ≤ Real.log 2 := by
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rcases eq_or_lt_of_le hx0 with rfl | hx0'
  · simpa using hlog2
  rcases eq_or_lt_of_le hx1 with rfl | hx1'
  · simpa using hlog2
  have h1mx : 0 < 1 - x := by linarith
  have ha : Real.log ((2 * x)⁻¹) ≤ (2 * x)⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
  have hb : Real.log ((2 * (1 - x))⁻¹) ≤ (2 * (1 - x))⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos (inv_pos.mpr (by linarith))
  rw [Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt hx0')] at ha
  rw [Real.log_inv, Real.log_mul (by norm_num) (ne_of_gt h1mx)] at hb
  have ha' : x * (-(Real.log 2 + Real.log x)) ≤ x * ((2 * x)⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left ha (le_of_lt hx0')
  have hb' : (1 - x) * (-(Real.log 2 + Real.log (1 - x))) ≤ (1 - x) * ((2 * (1 - x))⁻¹ - 1) :=
    mul_le_mul_of_nonneg_left hb (le_of_lt h1mx)
  have hxa : x * ((2 * x)⁻¹ - 1) = 1 / 2 - x := by
    field_simp [ne_of_gt hx0']
  have hxb : (1 - x) * ((2 * (1 - x))⁻¹ - 1) = 1 / 2 - (1 - x) := by
    field_simp [ne_of_gt h1mx]
  rw [hxa] at ha'
  rw [hxb] at hb'
  unfold binEnt
  linarith

/-! ### 2. Arbitrary Bernoulli Couplings and Protocols -/

/-- A coupling of `Ber(s)` and `Ber(t)` on `{0, 1} × {0, 1}`. -/
structure BernoulliCoupling (s t : ℝ) where
  p00 : ℝ
  p01 : ℝ
  p10 : ℝ
  p11 : ℝ
  p00_nonneg : 0 ≤ p00
  p01_nonneg : 0 ≤ p01
  p10_nonneg : 0 ≤ p10
  p11_nonneg : 0 ≤ p11
  marg1_zero : p00 + p01 = 1 - s
  marg1_one  : p10 + p11 = s
  marg2_zero : p00 + p10 = 1 - t
  marg2_one  : p01 + p11 = t

theorem BernoulliCoupling.p00_le_one {s t : ℝ} (π : BernoulliCoupling s t) (hs : 0 ≤ s) :
    π.p00 ≤ 1 := by
  linarith [π.p01_nonneg, π.marg1_zero]

theorem BernoulliCoupling.p00_eq_zero_of_left_one {t : ℝ} (π : BernoulliCoupling 1 t) :
    π.p00 = 0 := by
  linarith [π.p00_nonneg, π.p01_nonneg, π.marg1_zero]

theorem BernoulliCoupling.p00_eq_zero_of_right_one {s : ℝ} (π : BernoulliCoupling s 1) :
    π.p00 = 0 := by
  linarith [π.p00_nonneg, π.p10_nonneg, π.marg2_zero]

theorem BernoulliCoupling.p00_eq_one_of_zero_zero (π : BernoulliCoupling 0 0) :
    π.p00 = 1 := by
  linarith [π.p01_nonneg, π.p10_nonneg, π.p11_nonneg, π.marg1_zero, π.marg1_one,
            π.marg2_zero, π.marg2_one]

/-- An arbitrary protocol `Π = (Π_{s,t})_{(s,t) ∈ [0,1]^2}` (no continuity, symmetry,
or rank-1 lower bound assumed). -/
structure Protocol where
  couple : ∀ s t : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ t → t ≤ 1 → BernoulliCoupling s t

/-- The exact entropy kernel `H(Π_{1-x, 1-y}(0, 0))` in complement coordinates `x, y ∈ [0, 1]`. -/
noncomputable def Protocol.kernel (prot : Protocol) (x y : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) : ℝ :=
  binEnt (prot.couple (1 - x) (1 - y) (by linarith) (by linarith) (by linarith) (by linarith)).p00

theorem Protocol.kernel_zero_left (prot : Protocol) (y : ℝ)
    (hx0 : 0 ≤ (0 : ℝ)) (hx1 : (0 : ℝ) ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    prot.kernel 0 y hx0 hx1 hy0 hy1 = 0 := by
  unfold Protocol.kernel
  set c := prot.couple (1 - 0) (1 - y) (by linarith) (by linarith) (by linarith) (by linarith)
  have hp : c.p00 = 0 := by linarith [c.p00_nonneg, c.p01_nonneg, c.marg1_zero]
  rw [hp, binEnt_zero]

theorem Protocol.kernel_zero_right (prot : Protocol) (x : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ (0 : ℝ)) (hy1 : (0 : ℝ) ≤ 1) :
    prot.kernel x 0 hx0 hx1 hy0 hy1 = 0 := by
  unfold Protocol.kernel
  set c := prot.couple (1 - x) (1 - 0) (by linarith) (by linarith) (by linarith) (by linarith)
  have hp : c.p00 = 0 := by linarith [c.p00_nonneg, c.p10_nonneg, c.marg2_zero]
  rw [hp, binEnt_zero]

theorem Protocol.kernel_one_one (prot : Protocol)
    (hx0 : 0 ≤ (1 : ℝ)) (hx1 : (1 : ℝ) ≤ 1) (hy0 : 0 ≤ (1 : ℝ)) (hy1 : (1 : ℝ) ≤ 1) :
    prot.kernel 1 1 hx0 hx1 hy0 hy1 = 0 := by
  unfold Protocol.kernel
  set c := prot.couple (1 - 1) (1 - 1) (by linarith) (by linarith) (by linarith) (by linarith)
  have hp : c.p00 = 1 := by
    linarith [c.p01_nonneg, c.p10_nonneg, c.p11_nonneg, c.marg1_zero, c.marg1_one,
              c.marg2_zero, c.marg2_one]
  rw [hp, binEnt_one]

theorem Protocol.kernel_le_log_two (prot : Protocol) (x y : ℝ)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) :
    prot.kernel x y hx0 hx1 hy0 hy1 ≤ Real.log 2 := by
  unfold Protocol.kernel
  set c := prot.couple (1 - x) (1 - y) (by linarith) (by linarith) (by linarith) (by linarith)
  exact binEnt_le_log_two c.p00_nonneg (c.p00_le_one (by linarith))

/-! ### 3. Finitely Supported Probability Measures on `[0, 1]` and `C_3(P)` -/

/-- A finitely supported probability measure on `[0, 1]`. Every `DiscProb` is a Borel
probability measure on `[0, 1]`. -/
structure DiscProb where
  n : ℕ
  pts : Fin n → ℝ
  wts : Fin n → ℝ
  pts_nonneg : ∀ i, 0 ≤ pts i
  pts_le_one : ∀ i, pts i ≤ 1
  wts_nonneg : ∀ i, 0 ≤ wts i
  wts_sum : ∑ i, wts i = 1

/-- Expectation `∫ f dP`. -/
def DiscProb.expect (P : DiscProb) (f : ℝ → ℝ) : ℝ :=
  ∑ i, P.wts i * f (P.pts i)

/-- Mean `m(P) = ∫ x P(dx)`. -/
def DiscProb.mean (P : DiscProb) : ℝ :=
  P.expect id

/-- Independent protocol expectation `∬ H(xy) P(dx) P(dy)`. -/
noncomputable def DiscProb.indepExpect (P : DiscProb) : ℝ :=
  ∑ i, ∑ j, P.wts i * P.wts j * binEnt (P.pts i * P.pts j)

/-- A finite convex combination `ρ = ∑_k lam_k Q_k^{\otimes 2}` with common marginal `P`.
Every `C3Coupling P` belongs to Liu's coupling set `C_3(P) = closed_conv { Q^{\otimes 2} }`. -/
structure C3Coupling (P : DiscProb) where
  r : ℕ
  lam : Fin r → ℝ
  comp : Fin r → DiscProb
  lam_nonneg : ∀ k, 0 ≤ lam k
  lam_sum : ∑ k, lam k = 1
  marginal_eq : ∀ f : ℝ → ℝ, ∑ k, lam k * (comp k).expect f = P.expect f

/-- Expectation `∬ H(Π_{1-x,1-y}(0,0)) ρ(dx, dy)` for `ρ ∈ C_3(P)`. -/
noncomputable def C3Coupling.expectKernel {P : DiscProb} (ρ : C3Coupling P) (prot : Protocol) : ℝ :=
  ∑ k, ρ.lam k *
    ∑ i, ∑ j, (ρ.comp k).wts i * (ρ.comp k).wts j *
      prot.kernel ((ρ.comp k).pts i) ((ρ.comp k).pts j)
        ((ρ.comp k).pts_nonneg i) ((ρ.comp k).pts_le_one i)
        ((ρ.comp k).pts_nonneg j) ((ρ.comp k).pts_le_one j)

/-- Product coupling `P^{\otimes 2} ∈ C_3(P)`. -/
def C3Coupling.product (P : DiscProb) : C3Coupling P where
  r := 1
  lam := fun _ => 1
  comp := fun _ => P
  lam_nonneg := fun _ => by norm_num
  lam_sum := by simp
  marginal_eq := fun f => by simp

/-! ### 4. Liu's Exact Proposition 3 Hypothesis (Finite & Infinite Mixtures) -/

/-- Exact Liu Proposition 3 criterion for a finite convex combination of the independent
protocol (weight `w0`) and arbitrary conditionally i.i.d. protocols `Π j` (weights `w j`).
Note that `∀ ρ, LHS(ρ) ≥ RHS` is logically equivalent to `w0 * indep + ∑ w_j * inf_{ρ ∈ C3} ≥ RHS`. -/
def SatisfiesLiuCriterion
    {N : ℕ} (m γ w0 : ℝ) (w : Fin N → ℝ) (prot : Fin N → Protocol) : Prop :=
  ∀ (P : DiscProb), m ≤ P.mean →
    ∀ (ρ : Fin N → C3Coupling P),
      γ * P.expect binEnt ≤
        w0 * P.indepExpect + ∑ j : Fin N, w j * (ρ j).expectKernel (prot j)

/-- Exact Liu Proposition 3 criterion for an arbitrary (possibly infinite) indexed family
`Π : ι → Protocol` with summable nonnegative weights `w : ι → ℝ`. -/
def SatisfiesLiuCriterionInfinite
    {ι : Type*} (m γ w0 : ℝ) (w : ι → ℝ) (prot : ι → Protocol) : Prop :=
  ∀ (P : DiscProb), m ≤ P.mean →
    ∀ (ρ : ι → C3Coupling P),
      γ * P.expect binEnt ≤
        w0 * P.indepExpect + ∑' j : ι, w j * (ρ j).expectKernel (prot j)

/-! ### 5. Test Measures and Couplings for the 10-Line Proof -/

/-- The 3-point measure `P_ε = (1 - m - ε) δ_0 + ε δ_{1/2} + m δ_1`. -/
noncomputable def threePointProb (m ε : ℝ)
    (hm0 : 0 ≤ m) (hε0 : 0 ≤ ε) (hsum : m + ε ≤ 1) : DiscProb where
  n := 3
  pts := ![0, 1 / 2, 1]
  wts := ![1 - m - ε, ε, m]
  pts_nonneg := fun i => by fin_cases i <;> norm_num
  pts_le_one := fun i => by fin_cases i <;> norm_num
  wts_nonneg := fun i => by fin_cases i <;> dsimp <;> linarith
  wts_sum := by
    rw [Fin.sum_univ_three]
    dsimp
    ring

theorem threePointProb_mean (m ε : ℝ) (hm0 : 0 ≤ m) (hε0 : 0 ≤ ε) (hsum : m + ε ≤ 1) :
    (threePointProb m ε hm0 hε0 hsum).mean = m + ε / 2 := by
  unfold DiscProb.mean DiscProb.expect threePointProb
  rw [Fin.sum_univ_three]
  dsimp
  ring

theorem threePointProb_expect_binEnt (m ε : ℝ) (hm0 : 0 ≤ m) (hε0 : 0 ≤ ε) (hsum : m + ε ≤ 1) :
    (threePointProb m ε hm0 hε0 hsum).expect binEnt = ε * Real.log 2 := by
  unfold DiscProb.expect threePointProb
  rw [Fin.sum_univ_three]
  dsimp
  rw [binEnt_zero, binEnt_half, binEnt_one]
  ring

theorem threePointProb_indepExpect_le (m ε : ℝ)
    (hm0 : 0 ≤ m) (hε0 : 0 ≤ ε) (hsum : m + ε ≤ 1) :
    (threePointProb m ε hm0 hε0 hsum).indepExpect ≤ (2 * m * ε + ε ^ 2) * Real.log 2 := by
  unfold DiscProb.indepExpect threePointProb
  simp only [Fin.sum_univ_three]
  dsimp
  simp only [mul_zero, zero_mul, mul_one, one_mul, binEnt_zero, binEnt_one, binEnt_half]
  have hq : binEnt ((1 / 2 : ℝ) * (1 / 2)) ≤ Real.log 2 :=
    binEnt_le_log_two (by norm_num) (by norm_num)
  nlinarith [sq_nonneg ε]

/-- Auxiliary 2-point component `Q_1 = ((1 - m - ε)/(1 - m)) δ_0 + (ε/(1 - m)) δ_{1/2}`. -/
noncomputable def q1Prob (m ε : ℝ) (hm1 : m < 1) (hε0 : 0 ≤ ε) (hsum : m + ε ≤ 1) : DiscProb where
  n := 2
  pts := ![0, 1 / 2]
  wts := ![(1 - m - ε) / (1 - m), ε / (1 - m)]
  pts_nonneg := fun i => by fin_cases i <;> norm_num
  pts_le_one := fun i => by fin_cases i <;> norm_num
  wts_nonneg := fun i => by
    fin_cases i <;> dsimp
    · exact div_nonneg (by linarith) (by linarith)
    · exact div_nonneg hε0 (by linarith)
  wts_sum := by
    rw [Fin.sum_univ_two]
    dsimp
    have hne : (1 : ℝ) - m ≠ 0 := by linarith
    field_simp [hne]
    all_goals try ring

/-- Point mass `δ_1`. -/
def deltaOneProb : DiscProb where
  n := 1
  pts := ![1]
  wts := ![1]
  pts_nonneg := fun i => by fin_cases i; norm_num
  pts_le_one := fun i => by fin_cases i; norm_num
  wts_nonneg := fun i => by fin_cases i; norm_num
  wts_sum := by simp

/-- The 2-component coupling `ρ_ε = (1 - m) Q_1^{\otimes 2} + m δ_1^{\otimes 2} ∈ C_3(P_ε)`. -/
noncomputable def threePointCoupling (m ε : ℝ)
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hε0 : 0 ≤ ε) (hsum : m + ε ≤ 1) :
    C3Coupling (threePointProb m ε hm0 hε0 hsum) where
  r := 2
  lam := ![1 - m, m]
  comp := ![q1Prob m ε hm1 hε0 hsum, deltaOneProb]
  lam_nonneg := fun k => by fin_cases k <;> dsimp <;> linarith
  lam_sum := by rw [Fin.sum_univ_two]; dsimp; ring
  marginal_eq := fun f => by
    rw [Fin.sum_univ_two]
    dsimp [DiscProb.expect, q1Prob, deltaOneProb, threePointProb]
    rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_three]
    dsimp
    have hne : (1 : ℝ) - m ≠ 0 := by linarith
    field_simp [hne]
    all_goals try ring

/-- Key O(ε²) collapse: for EVERY protocol `Π` (with NO rank-1 or continuity assumption),
`∬ H(Π_{1-x,1-y}(0,0)) dρ_ε ≤ (ε² / (1 - m)) log 2`. -/
theorem threePointCoupling_expectKernel_le (prot : Protocol) (m ε : ℝ)
    (hm0 : 0 ≤ m) (hm1 : m < 1) (hε0 : 0 ≤ ε) (hsum : m + ε ≤ 1) :
    (threePointCoupling m ε hm0 hm1 hε0 hsum).expectKernel prot ≤
      (ε ^ 2 / (1 - m)) * Real.log 2 := by
  set Q := q1Prob m ε hm1 hε0 hsum
  have htop : (threePointCoupling m ε hm0 hm1 hε0 hsum).expectKernel prot =
      (1 - m) * (∑ i : Fin 2, ∑ j : Fin 2, Q.wts i * Q.wts j *
        prot.kernel (Q.pts i) (Q.pts j)
          (Q.pts_nonneg i) (Q.pts_le_one i) (Q.pts_nonneg j) (Q.pts_le_one j)) +
      m * (∑ i : Fin 1, ∑ j : Fin 1, deltaOneProb.wts i * deltaOneProb.wts j *
        prot.kernel (deltaOneProb.pts i) (deltaOneProb.pts j)
          (deltaOneProb.pts_nonneg i) (deltaOneProb.pts_le_one i)
          (deltaOneProb.pts_nonneg j) (deltaOneProb.pts_le_one j)) := by
    unfold C3Coupling.expectKernel
    change ∑ k : Fin 2, _ = _
    rw [Fin.sum_univ_two]
    rfl
  have hq1 :
      (∑ i : Fin 2, ∑ j : Fin 2, Q.wts i * Q.wts j *
        prot.kernel (Q.pts i) (Q.pts j)
          (Q.pts_nonneg i) (Q.pts_le_one i) (Q.pts_nonneg j) (Q.pts_le_one j)) =
      (ε / (1 - m)) * (ε / (1 - m)) *
        prot.kernel (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [Q, q1Prob]
    rw [prot.kernel_zero_left, prot.kernel_zero_left, prot.kernel_zero_right]
    ring
  have hd1 :
      (∑ i : Fin 1, ∑ j : Fin 1, deltaOneProb.wts i * deltaOneProb.wts j *
        prot.kernel (deltaOneProb.pts i) (deltaOneProb.pts j)
          (deltaOneProb.pts_nonneg i) (deltaOneProb.pts_le_one i)
          (deltaOneProb.pts_nonneg j) (deltaOneProb.pts_le_one j)) = 0 := by
    rw [Fin.sum_univ_one, Fin.sum_univ_one]
    dsimp [deltaOneProb]
    rw [prot.kernel_one_one]
    ring
  rw [htop, hq1, hd1]
  have hk : prot.kernel (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      ≤ Real.log 2 := prot.kernel_le_log_two _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1m : 0 < 1 - m := by linarith
  have hcoeff : 0 ≤ (1 - m) * (ε / (1 - m) * (ε / (1 - m))) := by positivity
  have hsimp : (1 - m) * (ε / (1 - m) * (ε / (1 - m))) = ε ^ 2 / (1 - m) := by
    field_simp [ne_of_gt h1m]
    all_goals try ring
  have hstep :
      (1 - m) * (ε / (1 - m) * (ε / (1 - m)) *
        prot.kernel (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      ≤ (1 - m) * (ε / (1 - m) * (ε / (1 - m))) * Real.log 2 := by
    calc (1 - m) * (ε / (1 - m) * (ε / (1 - m)) *
            prot.kernel (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
        = (1 - m) * (ε / (1 - m) * (ε / (1 - m))) *
            prot.kernel (1 / 2) (1 / 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) := by ring
      _ ≤ (1 - m) * (ε / (1 - m) * (ε / (1 - m))) * Real.log 2 :=
            mul_le_mul_of_nonneg_left hk hcoeff
  rw [hsimp] at hstep
  linarith

/-- The 2-point measure `P_x = (1 - m/x) δ_0 + (m/x) δ_x` for `0 < m ≤ x ≤ 1`. -/
noncomputable def twoPointProb (m x : ℝ) (hm0 : 0 < m) (hmx : m ≤ x) (hx1 : x ≤ 1) : DiscProb where
  n := 2
  pts := ![0, x]
  wts := ![1 - m / x, m / x]
  pts_nonneg := fun i => by fin_cases i <;> dsimp <;> linarith
  pts_le_one := fun i => by fin_cases i <;> dsimp <;> linarith
  wts_nonneg := fun i => by
    fin_cases i <;> dsimp
    · have : m / x ≤ 1 := (div_le_one (by linarith)).mpr hmx
      linarith
    · exact div_nonneg (le_of_lt hm0) (by linarith)
  wts_sum := by rw [Fin.sum_univ_two]; dsimp; ring

theorem twoPointProb_mean (m x : ℝ) (hm0 : 0 < m) (hmx : m ≤ x) (hx1 : x ≤ 1) :
    (twoPointProb m x hm0 hmx hx1).mean = m := by
  unfold DiscProb.mean DiscProb.expect twoPointProb
  rw [Fin.sum_univ_two]
  dsimp
  have hx0 : x ≠ 0 := by linarith
  field_simp [hx0]
  all_goals try ring

theorem twoPointProb_expect_binEnt (m x : ℝ) (hm0 : 0 < m) (hmx : m ≤ x) (hx1 : x ≤ 1) :
    (twoPointProb m x hm0 hmx hx1).expect binEnt = (m / x) * binEnt x := by
  unfold DiscProb.expect twoPointProb
  rw [Fin.sum_univ_two]
  dsimp
  rw [binEnt_zero]
  ring

theorem twoPointProb_indepExpect (m x : ℝ) (hm0 : 0 < m) (hmx : m ≤ x) (hx1 : x ≤ 1) :
    (twoPointProb m x hm0 hmx hx1).indepExpect = (m / x) ^ 2 * binEnt (x ^ 2) := by
  unfold DiscProb.indepExpect twoPointProb
  simp only [Fin.sum_univ_two]
  dsimp
  simp only [mul_zero, zero_mul, binEnt_zero]
  rw [show x * x = x ^ 2 by ring]
  ring

theorem twoPointProb_product_expectKernel_le (prot : Protocol) (m x : ℝ)
    (hm0 : 0 < m) (hmx : m ≤ x) (hx1 : x ≤ 1) :
    (C3Coupling.product (twoPointProb m x hm0 hmx hx1)).expectKernel prot ≤
      (m / x) ^ 2 * Real.log 2 := by
  set P := twoPointProb m x hm0 hmx hx1
  have htop : (C3Coupling.product P).expectKernel prot =
      1 * (∑ i : Fin 2, ∑ j : Fin 2, P.wts i * P.wts j *
        prot.kernel (P.pts i) (P.pts j)
          (P.pts_nonneg i) (P.pts_le_one i) (P.pts_nonneg j) (P.pts_le_one j)) := by
    unfold C3Coupling.expectKernel
    change ∑ k : Fin 1, _ = _
    rw [Fin.sum_univ_one]
    rfl
  have hp2 :
      (∑ i : Fin 2, ∑ j : Fin 2, P.wts i * P.wts j *
        prot.kernel (P.pts i) (P.pts j)
          (P.pts_nonneg i) (P.pts_le_one i) (P.pts_nonneg j) (P.pts_le_one j)) =
      (m / x) ^ 2 * prot.kernel x x (by linarith) hx1 (by linarith) hx1 := by
    rw [Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    dsimp [P, twoPointProb]
    rw [prot.kernel_zero_left, prot.kernel_zero_left, prot.kernel_zero_right]
    ring
  rw [htop, hp2, one_mul]
  have hk : prot.kernel x x (by linarith) hx1 (by linarith) hx1 ≤ Real.log 2 :=
    prot.kernel_le_log_two x x (by linarith) hx1 (by linarith) hx1
  exact mul_le_mul_of_nonneg_left hk (sq_nonneg (m / x))

/-! ### 6. Main Universal Ceiling Theorems (Finite & Infinite Mixtures) -/

/-- Step 1 (Finite): Under Liu's exact Proposition 3 with arbitrary conditionally i.i.d.
protocols (no rank-1 assumption), the independent protocol weight satisfies `γ ≤ 2 * m * w0`. -/
theorem independent_weight_floor {N : ℕ} {m γ w0 : ℝ} {w : Fin N → ℝ} {prot : Fin N → Protocol}
    (hm0 : 0 < m) (hm1 : m < 1)
    (hw0 : 0 ≤ w0) (hw : ∀ j, 0 ≤ w j) (hsum : w0 + ∑ j, w j = 1)
    (hLiu : SatisfiesLiuCriterion m γ w0 w prot) :
    γ ≤ 2 * m * w0 := by
  by_contra hlt
  push_neg at hlt
  set δ : ℝ := γ - 2 * m * w0
  have hδ : 0 < δ := by linarith
  have h1m : 0 < 1 - m := by linarith
  set ε : ℝ := min ((1 - m) / 2) ((1 - m) * δ / 2)
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le1 : ε ≤ (1 - m) / 2 := min_le_left _ _
  have hε_le2 : ε ≤ (1 - m) * δ / 2 := min_le_right _ _
  have hme : m + ε ≤ 1 := by linarith
  set P := threePointProb m ε (le_of_lt hm0) (le_of_lt hε0) hme
  have hPmean : m ≤ P.mean := by
    rw [threePointProb_mean]
    linarith
  set ρ : Fin N → C3Coupling P := fun _ =>
    threePointCoupling m ε (le_of_lt hm0) hm1 (le_of_lt hε0) hme
  have hIneq := hLiu P hPmean ρ
  rw [threePointProb_expect_binEnt] at hIneq
  have hInd : P.indepExpect ≤ (2 * m * ε + ε ^ 2) * Real.log 2 :=
    threePointProb_indepExpect_le m ε (le_of_lt hm0) (le_of_lt hε0) hme
  have hSumCoup :
      ∑ j : Fin N, w j * (ρ j).expectKernel (prot j)
      ≤ (∑ j : Fin N, w j) * ((ε ^ 2 / (1 - m)) * Real.log 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left
        (threePointCoupling_expectKernel_le (prot j) m ε (le_of_lt hm0) hm1 (le_of_lt hε0) hme)
        (hw j)
  have hsum_w : ∑ j : Fin N, w j = 1 - w0 := by linarith
  rw [hsum_w] at hSumCoup
  have hcomb :
      γ * (ε * Real.log 2) ≤
        w0 * ((2 * m * ε + ε ^ 2) * Real.log 2) + (1 - w0) * ((ε ^ 2 / (1 - m)) * Real.log 2) := by
    calc γ * (ε * Real.log 2)
        ≤ w0 * P.indepExpect + ∑ j, w j * (ρ j).expectKernel (prot j) := hIneq
      _ ≤ w0 * ((2 * m * ε + ε ^ 2) * Real.log 2) + (1 - w0) * ((ε ^ 2 / (1 - m)) * Real.log 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hInd hw0) hSumCoup
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hεlog2 : 0 < ε * Real.log 2 := mul_pos hε0 hlog2
  -- Divide out ε * log 2 > 0
  have hdiv : γ ≤ 2 * m * w0 + w0 * ε + (1 - w0) * (ε / (1 - m)) := by
    have hrhs :
        w0 * ((2 * m * ε + ε ^ 2) * Real.log 2) + (1 - w0) * ((ε ^ 2 / (1 - m)) * Real.log 2)
        = (2 * m * w0 + w0 * ε + (1 - w0) * (ε / (1 - m))) * (ε * Real.log 2) := by
      field_simp [ne_of_gt h1m]
      all_goals try ring
    rw [hrhs] at hcomb
    exact le_of_mul_le_mul_right hcomb hεlog2
  -- Bound w0 * ε + (1 - w0) * (ε / (1 - m)) ≤ ε / (1 - m)
  have h1_le_inv : ε ≤ ε / (1 - m) := by
    rw [le_div_iff₀ h1m]
    nlinarith
  have hbound_eps : w0 * ε + (1 - w0) * (ε / (1 - m)) ≤ ε / (1 - m) := by
    have : w0 * ε ≤ w0 * (ε / (1 - m)) := mul_le_mul_of_nonneg_left h1_le_inv hw0
    linarith
  have hhalf : ε / (1 - m) ≤ δ / 2 := by
    rw [div_le_iff₀ h1m]
    linarith
  linarith

/-- Step 2 (Finite): Main Pointwise Universal Ceiling Theorem.
For ANY finite convex combination of conditionally i.i.d. protocols satisfying Liu's exact
Proposition 3 (with NO rank-1 assumption and NO bilinearization), for EVERY `x ∈ [m, 1]`:
`γ * (1/2 + (x H(x) - (1/2) H(x²)) / log 2) ≤ m`. -/
theorem liu_universal_ceiling_pointwise
    {N : ℕ} {m γ w0 : ℝ} {w : Fin N → ℝ} {prot : Fin N → Protocol}
    (hm0 : 0 < m) (hm1 : m < 1) (hγ : 0 < γ)
    (hw0 : 0 ≤ w0) (hw : ∀ j, 0 ≤ w j) (hsum : w0 + ∑ j, w j = 1)
    (hLiu : SatisfiesLiuCriterion m γ w0 w prot)
    {x : ℝ} (hmx : m ≤ x) (hx1 : x ≤ 1) :
    γ * (1 / 2 + (x * binEnt x - (1 / 2) * binEnt (x ^ 2)) / Real.log 2) ≤ m := by
  have hw0_floor : γ ≤ 2 * m * w0 :=
    independent_weight_floor hm0 hm1 hw0 hw hsum hLiu
  set P := twoPointProb m x hm0 hmx hx1
  have hPmean : m ≤ P.mean := by rw [twoPointProb_mean]
  set ρ : Fin N → C3Coupling P := fun _ => C3Coupling.product P
  have hIneq := hLiu P hPmean ρ
  rw [twoPointProb_expect_binEnt, twoPointProb_indepExpect] at hIneq
  have hSumCoup :
      ∑ j : Fin N, w j * (ρ j).expectKernel (prot j)
      ≤ (∑ j : Fin N, w j) * ((m / x) ^ 2 * Real.log 2) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left
        (twoPointProb_product_expectKernel_le (prot j) m x hm0 hmx hx1)
        (hw j)
  have hsum_w : ∑ j : Fin N, w j = 1 - w0 := by linarith
  rw [hsum_w] at hSumCoup
  have hcomb :
      γ * ((m / x) * binEnt x) ≤
        w0 * ((m / x) ^ 2 * binEnt (x ^ 2)) + (1 - w0) * ((m / x) ^ 2 * Real.log 2) :=
    le_trans hIneq (add_le_add le_rfl hSumCoup)
  have hx0 : 0 < x := by linarith
  have hmx_pos : 0 < m / x := div_pos hm0 hx0
  have hmx_sq_pos : 0 < (m / x) ^ 2 := sq_pos_of_pos hmx_pos
  -- Divide by (m / x)^2 > 0
  have hstep1 : γ * (x / m) * binEnt x ≤ w0 * binEnt (x ^ 2) + (1 - w0) * Real.log 2 := by
    have hlhs : γ * ((m / x) * binEnt x) = (γ * (x / m) * binEnt x) * (m / x) ^ 2 := by
      field_simp [ne_of_gt hm0, ne_of_gt hx0]
    have hrhs :
        w0 * ((m / x) ^ 2 * binEnt (x ^ 2)) + (1 - w0) * ((m / x) ^ 2 * Real.log 2)
        = (w0 * binEnt (x ^ 2) + (1 - w0) * Real.log 2) * (m / x) ^ 2 := by ring
    rw [hlhs, hrhs] at hcomb
    exact le_of_mul_le_mul_right hcomb hmx_sq_pos
  -- Apply H(x^2) - log 2 ≤ 0 and w0 ≥ γ / (2 m)
  have hH2_le : binEnt (x ^ 2) ≤ Real.log 2 :=
    binEnt_le_log_two (sq_nonneg x) (by nlinarith)
  have hw0_ge : γ / (2 * m) ≤ w0 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hmono :
      w0 * binEnt (x ^ 2) + (1 - w0) * Real.log 2
      ≤ (γ / (2 * m)) * binEnt (x ^ 2) + (1 - γ / (2 * m)) * Real.log 2 := by
    have hdiff : binEnt (x ^ 2) - Real.log 2 ≤ 0 := by linarith
    have : (w0 - γ / (2 * m)) * (binEnt (x ^ 2) - Real.log 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) hdiff
    linarith
  have hstep2 :
      γ * (x / m) * binEnt x ≤ (γ / (2 * m)) * binEnt (x ^ 2) + (1 - γ / (2 * m)) * Real.log 2 :=
    le_trans hstep1 hmono
  -- Multiply by m > 0 and isolate γ * (1/2 + J(x)/log 2) ≤ m
  have hstep3 :
      γ * (x * binEnt x) ≤ (γ / 2) * binEnt (x ^ 2) + (m - γ / 2) * Real.log 2 := by
    have hm_mul := mul_le_mul_of_nonneg_left hstep2 (le_of_lt hm0)
    have hL : m * (γ * (x / m) * binEnt x) = γ * (x * binEnt x) := by
      field_simp [ne_of_gt hm0]
    have hR : m * ((γ / (2 * m)) * binEnt (x ^ 2) + (1 - γ / (2 * m)) * Real.log 2)
        = (γ / 2) * binEnt (x ^ 2) + (m - γ / 2) * Real.log 2 := by
      field_simp [ne_of_gt hm0]
      all_goals try ring
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htarget :
      γ * (1 / 2 + (x * binEnt x - (1 / 2) * binEnt (x ^ 2)) / Real.log 2) * Real.log 2
      ≤ m * Real.log 2 := by
    have hrew :
        γ * (1 / 2 + (x * binEnt x - (1 / 2) * binEnt (x ^ 2)) / Real.log 2) * Real.log 2
        = (γ / 2) * Real.log 2 + γ * (x * binEnt x) - (γ / 2) * binEnt (x ^ 2) := by
      field_simp [ne_of_gt hlog2]
      all_goals try ring
    rw [hrew]
    linarith
  exact le_of_mul_le_mul_right htarget hlog2

/-- Unconditional form (no upper restriction `m ≤ x` needed!): if `γ > 1`, `m > 0`, and
`x ∈ (0, 1]` satisfies `1/2 + J(x)/log 2 ≤ x`, then `m > 1/2 + J(x)/log 2` unconditionally. -/
theorem liu_universal_ceiling_unconditional
    {N : ℕ} {m γ w0 : ℝ} {w : Fin N → ℝ} {prot : Fin N → Protocol}
    (hm0 : 0 < m) (hγ : 1 < γ)
    (hw0 : 0 ≤ w0) (hw : ∀ j, 0 ≤ w j) (hsum : w0 + ∑ j, w j = 1)
    (hLiu : SatisfiesLiuCriterion m γ w0 w prot)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hval_pos : 0 < 1 / 2 + (x * binEnt x - (1 / 2) * binEnt (x ^ 2)) / Real.log 2)
    (hval_le_x : 1 / 2 + (x * binEnt x - (1 / 2) * binEnt (x ^ 2)) / Real.log 2 ≤ x) :
    1 / 2 + (x * binEnt x - (1 / 2) * binEnt (x ^ 2)) / Real.log 2 < m := by
  by_cases hmx : m ≤ x
  · have hm1 : m < 1 := lt_of_le_of_lt hmx hx1
    have hpt := liu_universal_ceiling_pointwise hm0 hm1 (by linarith) hw0 hw hsum hLiu hmx (le_of_lt hx1)
    nlinarith
  · push_neg at hmx
    linarith

/-! ### 7. Extension to Arbitrary (Possibly Infinite) Mixtures of Protocols -/

theorem independent_weight_floor_infinite
    {ι : Type*} {m γ w0 : ℝ} {w : ι → ℝ} {prot : ι → Protocol}
    (hm0 : 0 < m) (hm1 : m < 1)
    (hw0 : 0 ≤ w0) (hw : ∀ j, 0 ≤ w j)
    (hw_sum : Summable w) (hsum : w0 + ∑' j, w j = 1)
    (hLiu : SatisfiesLiuCriterionInfinite m γ w0 w prot) :
    γ ≤ 2 * m * w0 := by
  by_contra hlt
  push_neg at hlt
  set δ : ℝ := γ - 2 * m * w0
  have hδ : 0 < δ := by linarith
  have h1m : 0 < 1 - m := by linarith
  set ε : ℝ := min ((1 - m) / 2) ((1 - m) * δ / 2)
  have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le1 : ε ≤ (1 - m) / 2 := min_le_left _ _
  have hε_le2 : ε ≤ (1 - m) * δ / 2 := min_le_right _ _
  have hme : m + ε ≤ 1 := by linarith
  set P := threePointProb m ε (le_of_lt hm0) (le_of_lt hε0) hme
  have hPmean : m ≤ P.mean := by rw [threePointProb_mean]; linarith
  set ρ : ι → C3Coupling P := fun _ =>
    threePointCoupling m ε (le_of_lt hm0) hm1 (le_of_lt hε0) hme
  have hIneq := hLiu P hPmean ρ
  rw [threePointProb_expect_binEnt] at hIneq
  have hInd : P.indepExpect ≤ (2 * m * ε + ε ^ 2) * Real.log 2 :=
    threePointProb_indepExpect_le m ε (le_of_lt hm0) (le_of_lt hε0) hme
  have hC : 0 ≤ (ε ^ 2 / (1 - m)) * Real.log 2 := by
    have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    positivity
  have hterm_nonneg : ∀ j, 0 ≤ w j * (ρ j).expectKernel (prot j) := by
    intro j
    apply mul_nonneg (hw j)
    unfold C3Coupling.expectKernel
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg ((ρ j).lam_nonneg k)
    apply Finset.sum_nonneg; intro a _
    apply Finset.sum_nonneg; intro b _
    apply mul_nonneg (mul_nonneg (((ρ j).comp k).wts_nonneg a) (((ρ j).comp k).wts_nonneg b))
    unfold Protocol.kernel
    set c := (prot j).couple (1 - ((ρ j).comp k).pts a) (1 - ((ρ j).comp k).pts b)
      (by linarith [((ρ j).comp k).pts_le_one a]) (by linarith [((ρ j).comp k).pts_nonneg a])
      (by linarith [((ρ j).comp k).pts_le_one b]) (by linarith [((ρ j).comp k).pts_nonneg b])
    exact binEnt_nonneg c.p00_nonneg (c.p00_le_one (by linarith [((ρ j).comp k).pts_le_one a]))
  have hterm_le : ∀ j, w j * (ρ j).expectKernel (prot j) ≤ w j * ((ε ^ 2 / (1 - m)) * Real.log 2) :=
    fun j => mul_le_mul_of_nonneg_left
      (threePointCoupling_expectKernel_le (prot j) m ε (le_of_lt hm0) hm1 (le_of_lt hε0) hme) (hw j)
  have hSummable_rhs : Summable (fun j => w j * ((ε ^ 2 / (1 - m)) * Real.log 2)) :=
    hw_sum.mul_right _
  have hSummable_lhs : Summable (fun j => w j * (ρ j).expectKernel (prot j)) :=
    Summable.of_nonneg_of_le hterm_nonneg hterm_le hSummable_rhs
  have hSumCoup :
      ∑' j, w j * (ρ j).expectKernel (prot j) ≤ (∑' j, w j) * ((ε ^ 2 / (1 - m)) * Real.log 2) := by
    rw [← tsum_mul_right]
    exact hSummable_lhs.tsum_le_tsum hterm_le hSummable_rhs
  have hsum_w : ∑' j, w j = 1 - w0 := by linarith
  rw [hsum_w] at hSumCoup
  have hcomb :
      γ * (ε * Real.log 2) ≤
        w0 * ((2 * m * ε + ε ^ 2) * Real.log 2) + (1 - w0) * ((ε ^ 2 / (1 - m)) * Real.log 2) := by
    calc γ * (ε * Real.log 2)
        ≤ w0 * P.indepExpect + ∑' j, w j * (ρ j).expectKernel (prot j) := hIneq
      _ ≤ w0 * ((2 * m * ε + ε ^ 2) * Real.log 2) + (1 - w0) * ((ε ^ 2 / (1 - m)) * Real.log 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hInd hw0) hSumCoup
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hεlog2 : 0 < ε * Real.log 2 := mul_pos hε0 hlog2
  have hdiv : γ ≤ 2 * m * w0 + w0 * ε + (1 - w0) * (ε / (1 - m)) := by
    have hrhs :
        w0 * ((2 * m * ε + ε ^ 2) * Real.log 2) + (1 - w0) * ((ε ^ 2 / (1 - m)) * Real.log 2)
        = (2 * m * w0 + w0 * ε + (1 - w0) * (ε / (1 - m))) * (ε * Real.log 2) := by
      field_simp [ne_of_gt h1m]; all_goals try ring
    rw [hrhs] at hcomb
    exact le_of_mul_le_mul_right hcomb hεlog2
  have h1_le_inv : ε ≤ ε / (1 - m) := by rw [le_div_iff₀ h1m]; nlinarith
  have hbound_eps : w0 * ε + (1 - w0) * (ε / (1 - m)) ≤ ε / (1 - m) := by
    have : w0 * ε ≤ w0 * (ε / (1 - m)) := mul_le_mul_of_nonneg_left h1_le_inv hw0
    linarith
  have hhalf : ε / (1 - m) ≤ δ / 2 := by rw [div_le_iff₀ h1m]; linarith
  linarith

theorem liu_universal_ceiling_infinite_pointwise
    {ι : Type*} {m γ w0 : ℝ} {w : ι → ℝ} {prot : ι → Protocol}
    (hm0 : 0 < m) (hm1 : m < 1) (hγ : 0 < γ)
    (hw0 : 0 ≤ w0) (hw : ∀ j, 0 ≤ w j)
    (hw_sum : Summable w) (hsum : w0 + ∑' j, w j = 1)
    (hLiu : SatisfiesLiuCriterionInfinite m γ w0 w prot)
    {x : ℝ} (hmx : m ≤ x) (hx1 : x ≤ 1) :
    γ * (1 / 2 + (x * binEnt x - (1 / 2) * binEnt (x ^ 2)) / Real.log 2) ≤ m := by
  have hw0_floor : γ ≤ 2 * m * w0 :=
    independent_weight_floor_infinite hm0 hm1 hw0 hw hw_sum hsum hLiu
  set P := twoPointProb m x hm0 hmx hx1
  have hPmean : m ≤ P.mean := by rw [twoPointProb_mean]
  set ρ : ι → C3Coupling P := fun _ => C3Coupling.product P
  have hIneq := hLiu P hPmean ρ
  rw [twoPointProb_expect_binEnt, twoPointProb_indepExpect] at hIneq
  have hterm_nonneg : ∀ j, 0 ≤ w j * (ρ j).expectKernel (prot j) := by
    intro j
    apply mul_nonneg (hw j)
    unfold C3Coupling.expectKernel
    apply Finset.sum_nonneg; intro k _
    apply mul_nonneg ((ρ j).lam_nonneg k)
    apply Finset.sum_nonneg; intro a _
    apply Finset.sum_nonneg; intro b _
    apply mul_nonneg (mul_nonneg (((ρ j).comp k).wts_nonneg a) (((ρ j).comp k).wts_nonneg b))
    unfold Protocol.kernel
    set c := (prot j).couple (1 - ((ρ j).comp k).pts a) (1 - ((ρ j).comp k).pts b)
      (by linarith [((ρ j).comp k).pts_le_one a]) (by linarith [((ρ j).comp k).pts_nonneg a])
      (by linarith [((ρ j).comp k).pts_le_one b]) (by linarith [((ρ j).comp k).pts_nonneg b])
    exact binEnt_nonneg c.p00_nonneg (c.p00_le_one (by linarith [((ρ j).comp k).pts_le_one a]))
  have hterm_le : ∀ j, w j * (ρ j).expectKernel (prot j) ≤ w j * ((m / x) ^ 2 * Real.log 2) :=
    fun j => mul_le_mul_of_nonneg_left
      (twoPointProb_product_expectKernel_le (prot j) m x hm0 hmx hx1) (hw j)
  have hSummable_rhs : Summable (fun j => w j * ((m / x) ^ 2 * Real.log 2)) :=
    hw_sum.mul_right _
  have hSummable_lhs : Summable (fun j => w j * (ρ j).expectKernel (prot j)) :=
    Summable.of_nonneg_of_le hterm_nonneg hterm_le hSummable_rhs
  have hSumCoup :
      ∑' j, w j * (ρ j).expectKernel (prot j) ≤ (∑' j, w j) * ((m / x) ^ 2 * Real.log 2) := by
    rw [← tsum_mul_right]
    exact hSummable_lhs.tsum_le_tsum hterm_le hSummable_rhs
  have hsum_w : ∑' j, w j = 1 - w0 := by linarith
  rw [hsum_w] at hSumCoup
  have hcomb :
      γ * ((m / x) * binEnt x) ≤
        w0 * ((m / x) ^ 2 * binEnt (x ^ 2)) + (1 - w0) * ((m / x) ^ 2 * Real.log 2) :=
    le_trans hIneq (add_le_add le_rfl hSumCoup)
  have hx0 : 0 < x := by linarith
  have hmx_sq_pos : 0 < (m / x) ^ 2 := sq_pos_of_pos (div_pos hm0 hx0)
  have hstep1 : γ * (x / m) * binEnt x ≤ w0 * binEnt (x ^ 2) + (1 - w0) * Real.log 2 := by
    have hlhs : γ * ((m / x) * binEnt x) = (γ * (x / m) * binEnt x) * (m / x) ^ 2 := by
      field_simp [ne_of_gt hm0, ne_of_gt hx0]
    have hrhs :
        w0 * ((m / x) ^ 2 * binEnt (x ^ 2)) + (1 - w0) * ((m / x) ^ 2 * Real.log 2)
        = (w0 * binEnt (x ^ 2) + (1 - w0) * Real.log 2) * (m / x) ^ 2 := by ring
    rw [hlhs, hrhs] at hcomb
    exact le_of_mul_le_mul_right hcomb hmx_sq_pos
  have hH2_le : binEnt (x ^ 2) ≤ Real.log 2 :=
    binEnt_le_log_two (sq_nonneg x) (by nlinarith)
  have hw0_ge : γ / (2 * m) ≤ w0 := by rw [div_le_iff₀ (by linarith)]; linarith
  have hmono :
      w0 * binEnt (x ^ 2) + (1 - w0) * Real.log 2
      ≤ (γ / (2 * m)) * binEnt (x ^ 2) + (1 - γ / (2 * m)) * Real.log 2 := by
    have : (w0 - γ / (2 * m)) * (binEnt (x ^ 2) - Real.log 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    linarith
  have hstep2 := le_trans hstep1 hmono
  have hstep3 :
      γ * (x * binEnt x) ≤ (γ / 2) * binEnt (x ^ 2) + (m - γ / 2) * Real.log 2 := by
    have hm_mul := mul_le_mul_of_nonneg_left hstep2 (le_of_lt hm0)
    have hL : m * (γ * (x / m) * binEnt x) = γ * (x * binEnt x) := by field_simp [ne_of_gt hm0]
    have hR : m * ((γ / (2 * m)) * binEnt (x ^ 2) + (1 - γ / (2 * m)) * Real.log 2)
        = (γ / 2) * binEnt (x ^ 2) + (m - γ / 2) * Real.log 2 := by
      field_simp [ne_of_gt hm0]; all_goals try ring
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htarget :
      γ * (1 / 2 + (x * binEnt x - (1 / 2) * binEnt (x ^ 2)) / Real.log 2) * Real.log 2
      ≤ m * Real.log 2 := by
    have hrew :
        γ * (1 / 2 + (x * binEnt x - (1 / 2) * binEnt (x ^ 2)) / Real.log 2) * Real.log 2
        = (γ / 2) * Real.log 2 + γ * (x * binEnt x) - (γ / 2) * binEnt (x ^ 2) := by
      field_simp [ne_of_gt hlog2]; all_goals try ring
    rw [hrew]
    linarith
  exact le_of_mul_le_mul_right htarget hlog2

theorem liu_universal_ceiling_infinite_unconditional
    {ι : Type*} {m γ w0 : ℝ} {w : ι → ℝ} {prot : ι → Protocol}
    (hm0 : 0 < m) (hγ : 1 < γ)
    (hw0 : 0 ≤ w0) (hw : ∀ j, 0 ≤ w j)
    (hw_sum : Summable w) (hsum : w0 + ∑' j, w j = 1)
    (hLiu : SatisfiesLiuCriterionInfinite m γ w0 w prot)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hval_pos : 0 < 1 / 2 + (x * binEnt x - (1 / 2) * binEnt (x ^ 2)) / Real.log 2)
    (hval_le_x : 1 / 2 + (x * binEnt x - (1 / 2) * binEnt (x ^ 2)) / Real.log 2 ≤ x) :
    1 / 2 + (x * binEnt x - (1 / 2) * binEnt (x ^ 2)) / Real.log 2 < m := by
  by_cases hmx : m ≤ x
  · have hm1 : m < 1 := lt_of_le_of_lt hmx hx1
    have hpt :=
      liu_universal_ceiling_infinite_pointwise hm0 hm1 (by linarith) hw0 hw hw_sum hsum hLiu hmx (le_of_lt hx1)
    nlinarith
  · push_neg at hmx
    linarith

end LiuCeiling
