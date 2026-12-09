-- Prove2me | Theorems.hex_58.hex_94.Thm_Renaud2019_Parisian_Bridges_m4ActualPolicyCashByInverse
-- name    : Renaud2019.Parisian.Bridges.m4ActualPolicyCashByInverse
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:44:54.857186+00:00
-- url     : https://prove2.me/theorems/5894e2be-423c-5fc8-8ed3-7acc064be8f7
-- title:
--   Actual Parisian cash is an integral over paid levels
-- statement:
--   Apply the exact Stieltjes change of variables to the policy occupation-discount weight.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_68.hex_6b.Thm_Renaud2019_Parisian_Bridges_m4InverseCashChangeVariables
import Theorems.hex_2b.hex_2e.Thm_Renaud2019_Parisian_Bridges_m4ContinuousOccupationDiscount
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Theorems.hex_d6.hex_ac.Thm_AvramDividend_Classical_avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Turn the actual Parisian cash objective into a paid-level integral,
with the exact policy occupation discount at each genuine time of payout. -/

theorem Renaud2019.Parisian.Bridges.m4ActualPolicyCashByInverse {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (p q x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsParisianPolicy L x D) :
    let T (ω : Ω) (y : ℝ) := ⨅ (t : ℝ≥0) (_ : y < rightLimit D t ω), (t:ℝ≥0∞)
    let W (ω : Ω) (t : ℝ≥0) := ENNReal.ofReal
      (Real.exp (-q*(t:ℝ)-p*(negativeOccupation (riskProcess L x D) t ω).toReal))
    occupationPolicyValue L p q x D =
      ∫⁻ ω, (∫⁻ y in Ioi (0:ℝ), (if T ω y < ⊤ then W ω (T ω y).toNNReal else 0) ∂volume) ∂P := by sorry
