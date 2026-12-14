-- Prove2me | Theorems.hex_87.hex_93.Thm_TernaryGoldbach_MinorArcs_typeII_a2_v3
-- name    : TernaryGoldbach.MinorArcs.typeII_a2_v3
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-14T05:26:56.540401+00:00
-- url     : https://prove2.me/theorems/87936c57-9bf6-5b1f-8946-a41d4344e71d
-- title:
--   a2 v3 full preamble
-- statement:
--   a2 replica with all inline definitions in preamble for _check.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book
import Theorems.hex_1a.hex_b2.Thm_TernaryGoldbach_MinorArcs_typeII_639_probe_clean
set_option maxHeartbeats 4000000
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs

namespace Helfgott
noncomputable def typeII (α : AddCircle (1 : ℝ)) (x : ℝ) (U V : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
    (if Odd m then
      (∑ d ∈ m.divisors.filter (U < ·), ((ArithmeticFunction.moebius d : ℝ) : ℂ)) *
        expSum (fun n => if Odd n ∧ V < n then
          (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
          ((m : ℕ) • α)
    else 0)
end Helfgott

namespace TernaryGoldbach.MinorArcs
theorem approx2_abs {α x δ Q : ℝ} {a : ℤ} {q : ℕ} (_hx : 0 < x) (h : Approx2 α x δ a q Q) :
    ∃ k : ℤ, |2 * α - a / q - k| ≤ 1 / (q * Q) := by
  obtain ⟨-, -, ⟨k, hk⟩, hδ, -⟩ := h
  exact ⟨k, by rw [show 2 * α - a / q - k = δ / x by rw [hk]; ring]; exact hδ⟩
end TernaryGoldbach.MinorArcs

namespace TernaryGoldbach.MinorArcs
theorem pi_two_div_sq_le : 2 / π ^ 2 ≤ 0.2026425 := by
  have := Real.pi_gt_d6
  rw [div_le_iff₀ (by positivity)]; nlinarith

/-! ### `κ₁` and simple parameter facts -/

/-- `κ₁ ≤ 0.24083` at the second parameters. -/
theorem kap1_le_second {T : ℝ} (hT : 6e6 ≤ T) : kap1 (T ^ 3) (U2 T) (V2 T) ≤ 0.24083 := by
  have hT0 : 0 < T := by linarith
  have hU := U2_ge' hT
  have hV := V2_ge' hT
  have hz := zeta3_le
  have hz0 := zeta3_nonneg
  have h1 : √(T ^ 3 / V2 T) ≤ 1.73207 * T := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by linarith)]
    have : T ^ 3 = T * T ^ 2 := by ring
    nlinarith [sq_nonneg T]
  have h2 : zeta3 * √(T ^ 3 / V2 T) / U2 T ≤ 27 * (1.73207 * T) / (1224.99 * T) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have := mul_le_mul hz h1 (Real.sqrt_nonneg _) (by norm_num)
    have : 0 ≤ zeta3 * √(T ^ 3 / V2 T) := by positivity
    nlinarith
  have h3 : 27 * (1.73207 * T) / (1224.99 * T) ≤ 0.0381766 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  unfold kap1
  have := pi_two_div_sq_le
  linarith
end TernaryGoldbach.MinorArcs

namespace TernaryGoldbach.MinorArcs
theorem a1_M4_le {T : ℝ} (hT : 6e6 ≤ T) :
    8 * 1.4262 * T ^ 3 * √(kap1 (T ^ 3) (U2 T) (V2 T) * (1 / 2 + 1 / U2 T)) / √(V2 T) ≤
    8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) * (T ^ 2 * √T) := by
  have hT0 : 0 < T := by linarith
  have hκ := kap1_le_second hT
  have hκ0 : 0 ≤ kap1 (T ^ 3) (U2 T) (V2 T) := by unfold kap1; have := zeta3_nonneg; positivity
  have hU := U2_ge' hT
  have hV := V2_ge' hT
  have hsV : 0 < √(V2 T : ℝ) := Real.sqrt_pos.2 (by linarith)
  have h1 : kap1 (T ^ 3) (U2 T) (V2 T) * (1 / 2 + 1 / U2 T) ≤ 0.24083 * 0.50001 := by
    have : 1 / (U2 T : ℝ) ≤ 0.00001 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  have h2 : T ^ 3 / √(V2 T) ≤ 1.73207 * (T ^ 2 * √T) := by
    rw [div_le_iff₀ hsV]
    have h3 : √(0.33333 * T) ≤ √(V2 T) := Real.sqrt_le_sqrt hV
    have h4 : √(0.33333 * T) = √0.33333 * √T := Real.sqrt_mul (by norm_num) T
    have h5 : 1 ≤ 1.73207 * √0.33333 := by
      have : 0.577347 ≤ √0.33333 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    have hsT : √T * √T = T := Real.mul_self_sqrt hT0.le
    have : T ^ 3 ≤ 1.73207 * (T ^ 2 * √T) * √(0.33333 * T) := by
      rw [h4]
      have : T ^ 3 = T ^ 2 * (√T * √T) := by rw [hsT]; ring
      rw [this]
      have : 0 ≤ T ^ 2 * √T * √T := by positivity
      nlinarith
    calc T ^ 3 ≤ 1.73207 * (T ^ 2 * √T) * √(0.33333 * T) := this
      _ ≤ _ := by gcongr
  calc 8 * 1.4262 * T ^ 3 * √(kap1 (T ^ 3) (U2 T) (V2 T) * (1 / 2 + 1 / U2 T)) / √(V2 T)
      = 8 * 1.4262 * √(kap1 (T ^ 3) (U2 T) (V2 T) * (1 / 2 + 1 / U2 T)) * (T ^ 3 / √(V2 T)) := by
        ring
    _ ≤ 8 * 1.4262 * √(0.24083 * 0.50001) * (1.73207 * (T ^ 2 * √T)) := by gcongr
    _ = _ := by ring

/-- `y ↦ √y + 1/√y` is increasing on `[1, ∞)`. -/
theorem sqrt2_le : √(2 : ℝ) ≤ 1.414214 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num
theorem sqrtK4_le : √(0.24083 * 0.50001 : ℝ) ≤ 0.347014 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num
end TernaryGoldbach.MinorArcs

namespace Bridge
theorem etaTwo_eq_eta2 (t : ℝ) : Helfgott.etaTwo t = TernaryGoldbach.Helfgott.eta2 t := rfl
lemma etaTwo_eq_zero_of_one_le {t : ℝ} (h : 1 ≤ t) : Helfgott.etaTwo t = 0 := by
  rw [etaTwo_eq_eta2, TernaryGoldbach.Helfgott.eta2]
  have h0 : 0 < t := by linarith
  rw [if_pos h0]
  have hle : Real.log 2 ≤ |Real.log (2 * t)| := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log (by norm_num) (by linarith)
  rw [max_eq_right (by linarith), mul_zero]
theorem fourier_nsmul_coe (m : ℕ) (θ : ℝ) (n : ℤ) :
    fourier n ((m : ℕ) • (θ : AddCircle (1 : ℝ)))
      = TernaryGoldbach.e (θ * (m : ℝ) * (n : ℝ)) := by
  rw [← AddCircle.coe_nsmul, fourier_coe_apply]
  have h : ((m • θ : ℝ)) = (m : ℝ) * θ := by rw [nsmul_eq_mul]
  rw [h]
  unfold TernaryGoldbach.e
  congr 1
  push_cast
  ring
theorem expSum_II {θ x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) (V : ℕ) :
    Helfgott.expSum (fun n => if Odd n ∧ V < n then
        (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((Helfgott.etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
        ((m : ℕ) • (θ : AddCircle (1 : ℝ)))
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (if Odd n ∧ V < n then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            TernaryGoldbach.e (θ * m * n) *
            (TernaryGoldbach.Helfgott.eta2 (((m * n : ℕ) : ℝ) / x) : ℂ) else 0) := by
  unfold Helfgott.expSum
  set f : ℕ → ℂ := fun n =>
    (if Odd n ∧ V < n then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((Helfgott.etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ) else 0) *
      fourier (n : ℤ) ((m : ℕ) • (θ : AddCircle (1 : ℝ))) with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have hsupp' : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊, f n = 0 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact hf0
    · have hn' : ¬ (n ≤ ⌊x⌋₊) := fun h => hn (Finset.mem_Icc.2 ⟨by omega, h⟩)
      have hnlt : ⌊x⌋₊ < n := Nat.lt_of_not_le hn'
      have hxn : x < (n : ℝ) := by
        have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
          have : ⌊x⌋₊ + 1 ≤ n := by omega
          exact_mod_cast this
        linarith
      have hmn : x < ((m * n : ℕ) : ℝ) := by
        have h1 : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_left n (by omega : 0 < m)
        linarith
      have hnx : 1 ≤ ((m * n : ℕ) : ℝ) / x := by
        rw [le_div_iff₀ hx]; linarith
      have heta := etaTwo_eq_zero_of_one_le hnx
      simp only [hf, heta, Complex.ofReal_zero, mul_zero, zero_mul, ite_self]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) hsupp']
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases hcn : Odd n ∧ V < n
  · have hc : (Odd n ∧ V < n) = True := by simp [hcn]
    simp only [hf, hc, if_true]
    rw [fourier_nsmul_coe, etaTwo_eq_eta2]
    push_cast
    ring
  · simp only [hf, hcn, if_false]
    ring
theorem typeII_coe (θ x : ℝ) (U V : ℕ) (hx : 0 < x) :
    Helfgott.typeII (θ : AddCircle (1 : ℝ)) x U V = TernaryGoldbach.MinorArcs.typeII θ x U V := by
  unfold Helfgott.typeII TernaryGoldbach.MinorArcs.typeII
  refine Finset.sum_congr rfl fun m hm => ?_
  by_cases hoddm : Odd m
  · simp only [hoddm, if_true]
    rw [expSum_II hx (Finset.mem_Icc.1 hm).1 V]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    push_cast
    ring
  · simp only [hoddm, if_false]
end Bridge

namespace TernaryGoldbach.MinorArcs
theorem typeII_a2_v3 {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hq16 : T ^ 3 / U2 T < 16 * (q : ℝ)) :
    ‖Helfgott.typeII (α : AddCircle (1 : ℝ)) (T ^ 3) (U2 T) (V2 T)‖ ≤
      1.413 * (Real.log T * √(Real.log T)) * (T ^ 2 * √T) := by sorry
end TernaryGoldbach.MinorArcs
