-- Prove2me | Theorems.hex_8f.hex_5b.Thm_Renaud2019_Parisian_Bridges_m4FiniteStoppingPaymentPolicy
-- name    : Renaud2019.Parisian.Bridges.m4FiniteStoppingPaymentPolicy
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:06:27.805505+00:00
-- url     : https://prove2.me/theorems/8f5bb357-c6fe-529f-8346-50a87b840306
-- title:
--   Finite funded stopped payments define an admissible policy
-- statement:
--   Identify the payment measure as the sum of funded atoms, and use the funding rule to show negative reserves carry no dividend atom.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_13.hex_f1.Thm_Renaud2019_Parisian_Bridges_m4FinitePaymentAdapted
import Theorems.hex_34.hex_3f.Thm_Renaud2019_Parisian_Bridges_m4PaymentInverseStieltjes
import Theorems.hex_bb.hex_a8.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_rightContinuous
import Theorems.hex_d5.hex_54.Thm_AvramDividend_Classical_chat04_levy_joint_time_state_measurable
import Theorems.hex_d6.hex_ac.Thm_AvramDividend_Classical_avram_wave3_03_dividendMeasure_Icc_zero_eq_rightLimit
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Fed by funded payments at finitely many stopping instants, the
left-continuous cumulative strategy is an actual admissible policy and
its nonnegative payment measure is exactly the corresponding atoms. -/

theorem Renaud2019.Parisian.Bridges.m4FiniteStoppingPaymentPolicy {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (x : ℝ) (n : ℕ) (T : Fin n → Ω → ℝ≥0∞)
    (hT : ∀ i, IsStoppingTime 𝓕 (fun ω => (T i ω : WithTop ℝ≥0)))
    (d : Fin n → Ω → ℝ)
    (hd : ∀ i, Measurable[(hT i).measurableSpace] (d i))
    (hd0 : ∀ i ω, 0 ≤ d i ω)
    (hFund : ∀ (t : ℝ≥0) ω, (∑ i, if T i ω = (t:ℝ≥0∞) then d i ω else 0) ≤
      max 0 (x+L.X t ω-(∑ i, if T i ω < (t:ℝ≥0∞) then d i ω else 0))) :
    let D (t : ℝ≥0) (ω : Ω) := ∑ i, if T i ω < (t:ℝ≥0∞) then d i ω else 0
    IsParisianPolicy L x D ∧
    ∀ ω, (dividendMeasure D ω).restrict (Ici (0:ℝ)) = Measure.sum (fun i =>
      if T i ω < ⊤ then ENNReal.ofReal (d i ω) • Measure.dirac (T i ω).toReal else 0) := by sorry
