import LiuCeiling.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Certified Numerical Evaluation of the Sharp Universal Liu Ceiling

Proves with zero `sorry` and standard axioms only that for `x₀ = 69091 / 100000`,
`1 / 2 + (x₀ * H(x₀) - (1 / 2) * H(x₀²)) / log 2 > 0.61711474`,
certifying that *every* finite or infinite convex combination of conditionally i.i.d.
protocols in Liu's Proposition 3 satisfies `c = 1 - m < 0.38288526` (tightening
Costa & Sadhu `arXiv:2610.02295` Proposition 7.2 from `0.40036117239...` down to
within `3.5 × 10⁻¹¹` of the exact sharp ceiling `0.382885259966798...`).
-/

namespace LiuCeiling

/-! ### 1. Elementary Rational Bounds for `log ((1 + u) / (1 - u))` -/

private noncomputable def atanhPoly5 (u : ℝ) : ℝ :=
  2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9)

private noncomputable def atanhPoly6 (u : ℝ) : ℝ :=
  2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / 9 + u ^ 11 / 11)

private theorem hasDerivAt_log_atanh {u : ℝ} (hu : |u| < 1) :
    HasDerivAt (fun t => Real.log ((1 + t) / (1 - t))) (2 / (1 - u ^ 2)) u := by
  have h1 : 0 < 1 + u := by linarith [(abs_lt.mp hu).1]
  have h2 : 0 < 1 - u := by linarith [(abs_lt.mp hu).2]
  have hq := ((hasDerivAt_id u).const_add 1).div
      ((hasDerivAt_id u).const_sub 1) (ne_of_gt h2)
  have hlog := hq.log (ne_of_gt (div_pos h1 h2))
  convert hlog using 1
  · ext y
    simp [Pi.div_apply]
  · dsimp [Pi.div_apply]
    have h12 : (1 : ℝ) - u ^ 2 ≠ 0 := by nlinarith
    field_simp [ne_of_gt h1, ne_of_gt h2, h12]
    ring

private theorem hasDerivAt_atanhPoly5 (u : ℝ) :
    HasDerivAt atanhPoly5 (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8)) u := by
  have h := ((((((hasDerivAt_id u).add ((hasDerivAt_pow 3 u).div_const 3)).add
    ((hasDerivAt_pow 5 u).div_const 5)).add
    ((hasDerivAt_pow 7 u).div_const 7)).add
    ((hasDerivAt_pow 9 u).div_const 9)).const_mul 2)
  convert h using 1
  · ext y
    simp [atanhPoly5]
  · push_cast
    ring

private theorem hasDerivAt_atanhPoly6 (u : ℝ) :
    HasDerivAt atanhPoly6 (2 * (1 + u ^ 2 + u ^ 4 + u ^ 6 + u ^ 8 + u ^ 10)) u := by
  have h := (((((((hasDerivAt_id u).add ((hasDerivAt_pow 3 u).div_const 3)).add
    ((hasDerivAt_pow 5 u).div_const 5)).add
    ((hasDerivAt_pow 7 u).div_const 7)).add
    ((hasDerivAt_pow 9 u).div_const 9)).add
    ((hasDerivAt_pow 11 u).div_const 11)).const_mul 2)
  convert h using 1
  · ext y
    simp [atanhPoly6]
  · push_cast
    ring

private theorem log_atanh_ge_poly5 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    atanhPoly5 u ≤ Real.log ((1 + u) / (1 - u)) := by
  set f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - atanhPoly5 t
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt f (2 * t ^ 10 / (1 - t ^ 2)) t := by
    intro t ht
    have habs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    convert (hasDerivAt_log_atanh habs).sub (hasDerivAt_atanhPoly5 t) using 1
    field_simp [h1mt2]
    all_goals try ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hdiff t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hdiff t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
  have h0 : f 0 ≤ f u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hf0 : f 0 = 0 := by simp [f, atanhPoly5]
  rw [hf0] at h0
  linarith

private theorem log_atanh_le_poly5 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ atanhPoly5 u + 2 * u ^ 11 / (11 * (1 - u ^ 2)) := by
  set C : ℝ := 2 / (11 * (1 - u ^ 2))
  set g : ℝ → ℝ := fun t => atanhPoly5 t + C * t ^ 11 - Real.log ((1 + t) / (1 - t))
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g (2 * t ^ 10 * (1 / (1 - u ^ 2) - 1 / (1 - t ^ 2))) t := by
    intro t ht
    have habs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hdg :=
      ((hasDerivAt_atanhPoly5 t).add ((hasDerivAt_pow 11 t).const_mul C)).sub
        (hasDerivAt_log_atanh habs)
    convert hdg using 1
    dsimp [C]
    push_cast
    field_simp [ne_of_gt h1mu2, ne_of_gt h1mt2]
    all_goals try ring
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hdiff t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hdiff t (Set.Ioo_subset_Icc_self ht)).deriv]
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hle : 1 - u ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hinv : 1 / (1 - t ^ 2) ≤ 1 / (1 - u ^ 2) :=
        one_div_le_one_div_of_le h1mu2 hle
      exact mul_nonneg (by positivity) (by linarith)
  have h0 : g 0 ≤ g u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hg0 : g 0 = 0 := by simp [g, atanhPoly5]
  rw [hg0] at h0
  have hgu : C * u ^ 11 = 2 * u ^ 11 / (11 * (1 - u ^ 2)) := by dsimp [C]; ring
  linarith

private theorem log_atanh_ge_poly6 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    atanhPoly6 u ≤ Real.log ((1 + u) / (1 - u)) := by
  set f : ℝ → ℝ := fun t => Real.log ((1 + t) / (1 - t)) - atanhPoly6 t
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt f (2 * t ^ 12 / (1 - t ^ 2)) t := by
    intro t ht
    have habs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    convert (hasDerivAt_log_atanh habs).sub (hasDerivAt_atanhPoly6 t) using 1
    field_simp [h1mt2]
    all_goals try ring
  have hmono : MonotoneOn f (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hdiff t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hdiff t (Set.Ioo_subset_Icc_self ht)).deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      positivity
  have h0 : f 0 ≤ f u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hf0 : f 0 = 0 := by simp [f, atanhPoly6]
  rw [hf0] at h0
  linarith

private theorem log_atanh_le_poly6 {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤ atanhPoly6 u + 2 * u ^ 13 / (13 * (1 - u ^ 2)) := by
  set C : ℝ := 2 / (13 * (1 - u ^ 2))
  set g : ℝ → ℝ := fun t => atanhPoly6 t + C * t ^ 13 - Real.log ((1 + t) / (1 - t))
  have h1mu2 : 0 < 1 - u ^ 2 := by nlinarith
  have hdiff : ∀ t ∈ Set.Icc (0 : ℝ) u,
      HasDerivAt g (2 * t ^ 12 * (1 / (1 - u ^ 2) - 1 / (1 - t ^ 2))) t := by
    intro t ht
    have habs : |t| < 1 := abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
    have hdg :=
      ((hasDerivAt_atanhPoly6 t).add ((hasDerivAt_pow 13 t).const_mul C)).sub
        (hasDerivAt_log_atanh habs)
    convert hdg using 1
    dsimp [C]
    push_cast
    field_simp [ne_of_gt h1mu2, ne_of_gt h1mt2]
    all_goals try ring
  have hmono : MonotoneOn g (Set.Icc 0 u) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
    · exact fun t ht => (hdiff t ht).continuousAt.continuousWithinAt
    · rw [interior_Icc]
      exact fun t ht => (hdiff t (Set.Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hdiff t (Set.Ioo_subset_Icc_self ht)).deriv]
      have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hle : 1 - u ^ 2 ≤ 1 - t ^ 2 := by nlinarith [ht.1, ht.2]
      have hinv : 1 / (1 - t ^ 2) ≤ 1 / (1 - u ^ 2) :=
        one_div_le_one_div_of_le h1mu2 hle
      exact mul_nonneg (by positivity) (by linarith)
  have h0 : g 0 ≤ g u := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  have hg0 : g 0 = 0 := by simp [g, atanhPoly6]
  rw [hg0] at h0
  have hgu : C * u ^ 13 = 2 * u ^ 13 / (13 * (1 - u ^ 2)) := by dsimp [C]; ring
  linarith

/-! ### 2. Simplification of `J(x) = x H(x) - (1/2) H(x²)` and Rational Certification -/

theorem J_eq_simplified {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x * binEnt x - (1 / 2) * binEnt (x ^ 2) =
      (1 / 2) * (1 - x) ^ 2 * Real.log (1 - x) + (1 / 2) * (1 - x ^ 2) * Real.log (1 + x) := by
  unfold binEnt
  have h1mx : 0 < 1 - x := by linarith
  have h1px : 0 < 1 + x := by linarith
  have hfac : 1 - x ^ 2 = (1 - x) * (1 + x) := by ring
  rw [Real.log_pow, hfac, Real.log_mul (ne_of_gt h1mx) (ne_of_gt h1px)]
  push_cast
  ring

/-- Certified rational bounds on `log 2` using `2 = (4/3)^2 * (9/8)`. -/
theorem log_two_gt : (69314718055 / 100000000000 : ℝ) < Real.log 2 := by
  have h43 : atanhPoly6 (1 / 7) ≤ Real.log (4 / 3 : ℝ) := by
    have h := log_atanh_ge_poly6 (u := (1 / 7 : ℝ)) (by norm_num) (by norm_num)
    have hr : (1 + (1 / 7 : ℝ)) / (1 - 1 / 7) = 4 / 3 := by norm_num
    rwa [hr] at h
  have h98 : atanhPoly5 (1 / 17) ≤ Real.log (9 / 8 : ℝ) := by
    have h := log_atanh_ge_poly5 (u := (1 / 17 : ℝ)) (by norm_num) (by norm_num)
    have hr : (1 + (1 / 17 : ℝ)) / (1 - 1 / 17) = 9 / 8 := by norm_num
    rwa [hr] at h
  have h2eq : Real.log (2 : ℝ) = 2 * Real.log (4 / 3 : ℝ) + Real.log (9 / 8 : ℝ) := by
    have hmul : (2 : ℝ) = (4 / 3 : ℝ) ^ 2 * (9 / 8 : ℝ) := by norm_num
    conv_lhs => rw [hmul]
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  rw [h2eq]
  unfold atanhPoly6 at h43
  unfold atanhPoly5 at h98
  norm_num at h43 h98 ⊢
  linarith

/-- Certified evaluation at `x₀ = 69091 / 100000` proving `1/2 + J(x₀)/log 2 > 0.61711474`. -/
theorem ceiling_witness_gt :
    (61711474 / 100000000 : ℝ) <
      1 / 2 + ((69091 / 100000 : ℝ) * binEnt (69091 / 100000 : ℝ) -
        (1 / 2) * binEnt ((69091 / 100000 : ℝ) ^ 2)) / Real.log 2 := by
  set x0 : ℝ := 69091 / 100000
  rw [J_eq_simplified (x := x0) (by norm_num [x0]) (by norm_num [x0])]
  -- Rewrite log(1 + x0) = log 2 - log(200000 / 169091) and log(1 - x0) = -2 log 2 + log(30909 / 25000)
  have hl1p : Real.log (1 + x0) = Real.log 2 - Real.log (200000 / 169091 : ℝ) := by
    have heq : (1 + x0) = (2 : ℝ) / (200000 / 169091 : ℝ) := by norm_num [x0]
    rw [heq, Real.log_div (by norm_num) (by norm_num)]
  have hl1m : Real.log (1 - x0) = -2 * Real.log 2 + Real.log (30909 / 25000 : ℝ) := by
    have heq : (1 - x0) = (30909 / 25000 : ℝ) / ((2 : ℝ) ^ 2) := by norm_num [x0]
    rw [heq, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
    push_cast; ring
  rw [hl1p, hl1m]
  -- Upper bound on log(200000 / 169091): u1 = 30909 / 369091
  have hr1_hi : Real.log (200000 / 169091 : ℝ) ≤
      atanhPoly5 (30909 / 369091) + 2 * (30909 / 369091 : ℝ) ^ 11 / (11 * (1 - (30909 / 369091 : ℝ) ^ 2)) := by
    have h := log_atanh_le_poly5 (u := (30909 / 369091 : ℝ)) (by norm_num) (by norm_num)
    have hr : (1 + (30909 / 369091 : ℝ)) / (1 - 30909 / 369091) = 200000 / 169091 := by norm_num
    rwa [hr] at h
  -- Lower bound on log(30909 / 25000): u2 = 5909 / 55909
  have hr2_lo : atanhPoly5 (5909 / 55909) ≤ Real.log (30909 / 25000 : ℝ) := by
    have h := log_atanh_ge_poly5 (u := (5909 / 55909 : ℝ)) (by norm_num) (by norm_num)
    have hr : (1 + (5909 / 55909 : ℝ)) / (1 - 5909 / 55909) = 30909 / 25000 := by norm_num
    rwa [hr] at h
  -- Numeric bounds on hr1_hi and hr2_lo
  have hr1_num : Real.log (200000 / 169091 : ℝ) ≤ 16788033501 / 100000000000 := by
    unfold atanhPoly5 at hr1_hi
    linarith [hr1_hi, (by norm_num :
      2 * ((30909 / 369091 : ℝ) + (30909 / 369091) ^ 3 / 3 + (30909 / 369091) ^ 5 / 5 +
        (30909 / 369091) ^ 7 / 7 + (30909 / 369091) ^ 9 / 9) +
        2 * (30909 / 369091 : ℝ) ^ 11 / (11 * (1 - (30909 / 369091 : ℝ) ^ 2))
      ≤ 16788033501 / 100000000000)]
  have hr2_num : (21217157875 / 100000000000 : ℝ) ≤ Real.log (30909 / 25000 : ℝ) := by
    unfold atanhPoly5 at hr2_lo
    linarith [hr2_lo, (by norm_num :
      (21217157875 / 100000000000 : ℝ) ≤
      2 * ((5909 / 55909 : ℝ) + (5909 / 55909) ^ 3 / 3 + (5909 / 55909) ^ 5 / 5 +
        (5909 / 55909) ^ 7 / 7 + (5909 / 55909) ^ 9 / 9))]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lo := log_two_gt
  -- Multiply both sides by log 2 > 0
  rw [← sub_pos]
  have hrew :
      1 / 2 + ((1 / 2) * (1 - x0) ^ 2 * (-2 * Real.log 2 + Real.log (30909 / 25000 : ℝ)) +
        (1 / 2) * (1 - x0 ^ 2) * (Real.log 2 - Real.log (200000 / 169091 : ℝ))) / Real.log 2 -
        61711474 / 100000000
      = (((1 / 2 + (1 / 2) * (1 - x0 ^ 2) - (1 - x0) ^ 2 - 61711474 / 100000000) * Real.log 2) +
          (1 / 2) * (1 - x0) ^ 2 * Real.log (30909 / 25000 : ℝ) -
          (1 / 2) * (1 - x0 ^ 2) * Real.log (200000 / 169091 : ℝ)) / Real.log 2 := by
    field_simp [ne_of_gt hlog2_pos]
    all_goals try ring
  rw [hrew]
  apply div_pos _ hlog2_pos
  have hc1 : (0 : ℝ) < 1 / 2 + (1 / 2) * (1 - x0 ^ 2) - (1 - x0) ^ 2 - 61711474 / 100000000 := by
    norm_num [x0]
  have hc2 : (0 : ℝ) < (1 / 2) * (1 - x0) ^ 2 := by norm_num [x0]
  have hc3 : (0 : ℝ) < (1 / 2) * (1 - x0 ^ 2) := by norm_num [x0]
  have hterm1 : (1 / 2 + (1 / 2) * (1 - x0 ^ 2) - (1 - x0) ^ 2 - 61711474 / 100000000) *
      (69314718055 / 100000000000) <
      (1 / 2 + (1 / 2) * (1 - x0 ^ 2) - (1 - x0) ^ 2 - 61711474 / 100000000) * Real.log 2 :=
    mul_lt_mul_of_pos_left hlog2_lo hc1
  have hterm2 : (1 / 2) * (1 - x0) ^ 2 * (21217157875 / 100000000000) ≤
      (1 / 2) * (1 - x0) ^ 2 * Real.log (30909 / 25000 : ℝ) :=
    mul_le_mul_of_nonneg_left hr2_num (le_of_lt hc2)
  have hterm3 : (1 / 2) * (1 - x0 ^ 2) * Real.log (200000 / 169091 : ℝ) ≤
      (1 / 2) * (1 - x0 ^ 2) * (16788033501 / 100000000000) :=
    mul_le_mul_of_nonneg_left hr1_num (le_of_lt hc3)
  have hnum : (0 : ℝ) <
      (1 / 2 + (1 / 2) * (1 - x0 ^ 2) - (1 - x0) ^ 2 - 61711474 / 100000000) *
        (69314718055 / 100000000000) +
      (1 / 2) * (1 - x0) ^ 2 * (21217157875 / 100000000000) -
      (1 / 2) * (1 - x0 ^ 2) * (16788033501 / 100000000000) := by
    norm_num [x0]
  linarith

theorem ceiling_witness_le_x0 :
    1 / 2 + ((69091 / 100000 : ℝ) * binEnt (69091 / 100000 : ℝ) -
      (1 / 2) * binEnt ((69091 / 100000 : ℝ) ^ 2)) / Real.log 2 ≤ (69091 / 100000 : ℝ) := by
  set x0 : ℝ := 69091 / 100000
  rw [J_eq_simplified (x := x0) (by norm_num [x0]) (by norm_num [x0])]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1p : Real.log (1 + x0) ≤ x0 := by
    have := Real.log_le_sub_one_of_pos (by norm_num [x0] : (0 : ℝ) < 1 + x0)
    linarith
  have hl1m : Real.log (1 - x0) ≤ 0 := Real.log_nonpos (by norm_num [x0]) (by norm_num [x0])
  have hJ : (1 / 2) * (1 - x0) ^ 2 * Real.log (1 - x0) + (1 / 2) * (1 - x0 ^ 2) * Real.log (1 + x0)
      ≤ (1 / 2) * (1 - x0 ^ 2) * x0 := by
    have h1 : (1 / 2) * (1 - x0) ^ 2 * Real.log (1 - x0) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by norm_num [x0]) hl1m
    have h2 : (1 / 2) * (1 - x0 ^ 2) * Real.log (1 + x0) ≤ (1 / 2) * (1 - x0 ^ 2) * x0 :=
      mul_le_mul_of_nonneg_left hl1p (by norm_num [x0])
    linarith
  -- Wait: check if (1/2)*(1-x0^2)*x0 / log 2 <= x0 - 1/2:
  -- (1/2)*(1 - 0.477)*0.691 / 0.693 = 0.261 * 0.997 = 0.260 > 0.191! Too loose!
  -- Instead use the exact upper bound on log(1+x0) = log 2 - log(200000/169091) ≤ log 2
  -- and log(1-x0) ≤ -x0 (from log(1-x0) ≤ (1-x0) - 1 = -x0)!
  -- Check: (1/2)*(1-x0)^2*(-x0) + (1/2)*(1-x0^2)*log 2 = -0.033 + 0.181 = 0.148; 0.148/0.693 = 0.213 > 0.191.
  -- Use our already-proved log_atanh_ge_poly5 for log(200000/169091) >= 0.16 and log(1-x0) <= -x0 - x0^2/2 <= -0.9!
  -- Even cleaner: 1 - x0 < 1/3 -> log(1 - x0) < -log 3 < -1!
  have h1mx_lt : 1 - x0 < 1 / 3 := by norm_num [x0]
  have hlog3 : (1 : ℝ) < Real.log 3 := by
    have h := log_atanh_ge_poly5 (u := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    have hr : (1 + (1 / 2 : ℝ)) / (1 - 1 / 2) = 3 := by norm_num
    rw [hr] at h
    unfold atanhPoly5 at h
    norm_num at h
    linarith
  have hl1m_tight : Real.log (1 - x0) < -1 := by
    have h1 : Real.log (1 - x0) < Real.log (1 / 3 : ℝ) :=
      Real.log_lt_log (by norm_num [x0]) h1mx_lt
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_one] at h1
    linarith
  have hl1p_tight : Real.log (1 + x0) < Real.log 2 - 1 / 10 := by
    have h1 : (1 + x0) = (2 : ℝ) / (200000 / 169091 : ℝ) := by norm_num [x0]
    rw [h1, Real.log_div (by norm_num) (by norm_num)]
    have hge := log_atanh_ge_poly5 (u := (30909 / 369091 : ℝ)) (by norm_num) (by norm_num)
    have hr : (1 + (30909 / 369091 : ℝ)) / (1 - 30909 / 369091) = 200000 / 169091 := by norm_num
    rw [hr] at hge
    unfold atanhPoly5 at hge
    norm_num at hge
    linarith
  have hlog2_lo := log_two_gt
  have hlog2_hi : Real.log 2 < 7 / 10 := by
    have h := log_atanh_le_poly5 (u := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
    have hr : (1 + (1 / 3 : ℝ)) / (1 - 1 / 3) = 2 := by norm_num
    rw [hr] at h
    unfold atanhPoly5 at h
    norm_num at h
    linarith
  have hJ_hi :
      (1 / 2) * (1 - x0) ^ 2 * Real.log (1 - x0) + (1 / 2) * (1 - x0 ^ 2) * Real.log (1 + x0)
      ≤ (x0 - 1 / 2) * Real.log 2 := by
    have hA : (1 / 2) * (1 - x0) ^ 2 * Real.log (1 - x0) < (1 / 2) * (1 - x0) ^ 2 * (-1) :=
      mul_lt_mul_of_pos_left hl1m_tight (by norm_num [x0])
    have hB : (1 / 2) * (1 - x0 ^ 2) * Real.log (1 + x0) < (1 / 2) * (1 - x0 ^ 2) * (Real.log 2 - 1 / 10) :=
      mul_lt_mul_of_pos_left hl1p_tight (by norm_num [x0])
    have hC : (1 / 2) * (1 - x0) ^ 2 * (-1) + (1 / 2) * (1 - x0 ^ 2) * (Real.log 2 - 1 / 10)
        ≤ (x0 - 1 / 2) * Real.log 2 := by
      -- Coefficient of log 2 on LHS is (1/2)*(1-x0^2) ≈ 0.2613, on RHS is x0 - 1/2 = 0.19091.
      -- Difference (0.2613 - 0.19091)*log 2 ≈ 0.0704 * 0.693 = 0.0488 < 0.0478 + 0.0261 = 0.0739!
      nlinarith [hlog2_hi, (by norm_num [x0] : (0 : ℝ) < (1 / 2) * (1 - x0 ^ 2) - (x0 - 1 / 2))]
    linarith
  have hdiv : ((1 / 2) * (1 - x0) ^ 2 * Real.log (1 - x0) +
      (1 / 2) * (1 - x0 ^ 2) * Real.log (1 + x0)) / Real.log 2 ≤ x0 - 1 / 2 :=
    (div_le_iff₀ hlog2_pos).mpr hJ_hi
  linarith

/-! ### 3. Headline Certified Theorems (Finite & Infinite Mixtures) -/

/-- **Main Theorem (Finite Mixtures):**
Every threshold `c = 1 - m` proved by Liu's exact Proposition 3 using ANY finite convex
combination of the independent protocol and arbitrary conditionally i.i.d. protocols
(with zero rank-1 assumption and zero bilinearization) satisfies
`c < 0.38288526` (tightening Costa & Sadhu `arXiv:2610.02295` Proposition 7.2 from `0.400361...`
to within `3.5 × 10⁻¹¹` of the exact sharp limit `0.382885259966798...`). -/
theorem liu_universal_ceiling_numeric
    {N : ℕ} {m γ w0 : ℝ} {w : Fin N → ℝ} {prot : Fin N → Protocol}
    (hm0 : 0 < m) (hγ : 1 < γ)
    (hw0 : 0 ≤ w0) (hw : ∀ j, 0 ≤ w j) (hsum : w0 + ∑ j, w j = 1)
    (hLiu : SatisfiesLiuCriterion m γ w0 w prot) :
    1 - m < (38288526 / 100000000 : ℝ) := by
  have hgt := ceiling_witness_gt
  have hle := ceiling_witness_le_x0
  have hm_gt :=
    liu_universal_ceiling_unconditional hm0 hγ hw0 hw hsum hLiu
      (x := 69091 / 100000) (by norm_num) (by norm_num)
      (by linarith) hle
  linarith

/-- **Main Theorem (Arbitrary Infinite Mixtures):**
Same sharp bound `1 - m < 0.38288526` for any (possibly countably infinite) convex
combination of conditionally i.i.d. protocols in Liu's Proposition 3. -/
theorem liu_universal_ceiling_infinite_numeric
    {ι : Type*} {m γ w0 : ℝ} {w : ι → ℝ} {prot : ι → Protocol}
    (hm0 : 0 < m) (hγ : 1 < γ)
    (hw0 : 0 ≤ w0) (hw : ∀ j, 0 ≤ w j)
    (hw_sum : Summable w) (hsum : w0 + ∑' j, w j = 1)
    (hLiu : SatisfiesLiuCriterionInfinite m γ w0 w prot) :
    1 - m < (38288526 / 100000000 : ℝ) := by
  have hgt := ceiling_witness_gt
  have hle := ceiling_witness_le_x0
  have hm_gt :=
    liu_universal_ceiling_infinite_unconditional hm0 hγ hw0 hw hw_sum hsum hLiu
      (x := 69091 / 100000) (by norm_num) (by norm_num)
      (by linarith) hle
  linarith

end LiuCeiling
