-- Prove2me | Theorems.hex_4d.hex_99.Thm_Kyprianou_Ch08_StageB_continuousGeometricRenewalDensityV1
-- name    : Kyprianou.Ch08.StageB.continuousGeometricRenewalDensityV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:41:06.734846+00:00
-- url     : https://prove2.me/theorems/4d99969f-f902-4545-a9db-e826baa79923
-- title:
--   Continuous geometric renewal density and exact cumulative law
-- statement:
--   A continuous causal subcritical kernel has a positive-side continuous renewal density, with its exact cumulative, mass, weighted bound and convolution renewal equation.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_65.hex_31.Thm_Kyprianou_Ch08_StageB_weightedGeometricDensityBoundV1
import Theorems.hex_00.hex_52.Thm_Kyprianou_Ch08_StageB_nonnegativeCausalSeriesPointwiseRenewalV1
import Theorems.hex_84.hex_ff.Thm_AvramDividend_Classical_causal_subunit_shifted_renewal_density_continuous_integrable_at_zero
import Theorems.hex_c1.hex_2a.Thm_AvramDividend_Classical_causal_subunit_any_real_recursion_power_bounds
import Theorems.hex_5a.hex_f3.Thm_AvramDividend_Classical_causal_full_convolution_powers_zero_nonpositive
import Theorems.hex_ea.hex_71.Thm_AvramDividend_Classical_causal_subunit_full_convolution_pointwise_integrable
import Theorems.hex_66.hex_7e.Thm_AvramDividend_Classical_causal_subunit_shifted_renewal_series_summable
import Theorems.hex_70.hex_ab.Thm_AvramDividend_Classical_nonnegative_real_causal_convolution_powers_density_identification
import Theorems.hex_1e.hex_4f.Thm_AvramDividend_Classical_renewal_measure_positive_interval_cumulative_eq_series_integral
import Theorems.hex_45.hex_56.Thm_AvramDividend_Classical_contDiffOn_one_const_add_intervalIntegral
import Theorems.hex_f4.hex_d3.Thm_AvramDividend_Classical_causal_subunit_renewal_density_l1_resolvent_for_any_recursion
import Theorems.hex_7c.hex_57.Thm_AvramDividend_Classical_causal_renewal_shifted_tsum_eq_unshifted
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open AvramDividend.Classical MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem Kyprianou.Ch08.StageB.continuousGeometricRenewalDensityV1 (κ W : ℝ → ℝ) (ρ c : ℝ)
    (hρpos : 0 < ρ) (hρlt : ρ < 1)
    (hcont : ContinuousOn κ (Ioi (0 : ℝ)))
    (hκmeas : Measurable κ)
    (hanti : AntitoneOn κ (Ioi (0 : ℝ)))
    (hkzero : ∀ t : ℝ, t ≤ 0 → κ t = 0)
    (hkpos : ∀ t : ℝ, 0 ≤ κ t)
    (hkL1 : IntegrableOn κ (Ioi (0 : ℝ)) volume)
    (hmass : (∫ t in Ioi (0 : ℝ), κ t) = ρ)
    (M : ℕ → Measure ℝ)
    (hM0 : M 0 = Measure.dirac (0 : ℝ))
    (hMrec : ∀ n : ℕ, M (n + 1) =
      (volume.withDensity (fun x : ℝ => ENNReal.ofReal (κ x))).conv (M n))
    (hW : ∀ x : ℝ, 0 < x →
      W x - W 0 = c * ((Measure.sum M) (Ioc (0 : ℝ) x)).toReal) :
    ∃ R : ℝ → ℝ, Measurable R ∧ Integrable R volume ∧
      ContinuousOn R (Ioi 0) ∧ (∀ x, 0 ≤ R x) ∧
      (∀ x, x ≤ 0 → R x = 0) ∧
      (∫ x, R x) = ρ/(1-ρ) ∧
      (∃ B : ℝ, 0 ≤ B ∧ ∀ x : ℝ, ‖x * R x‖ ≤ B) ∧
      (∀ x : ℝ, R x = κ x + ∫ y : ℝ, κ y * R (x-y)) ∧
      (∀ x > 0, W x = W 0 + c * ∫ y in (0 : ℝ)..x, R y) := by sorry
