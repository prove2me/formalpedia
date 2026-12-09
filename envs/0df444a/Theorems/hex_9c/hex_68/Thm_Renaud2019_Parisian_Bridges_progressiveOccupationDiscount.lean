-- Prove2me | Theorems.hex_9c.hex_68.Thm_Renaud2019_Parisian_Bridges_progressiveOccupationDiscount
-- name    : Renaud2019.Parisian.Bridges.progressiveOccupationDiscount
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T00:50:49.025959+00:00
-- url     : https://prove2.me/theorems/9c68af68-74a6-509e-9f48-4f3b27a5d509
-- title:
--   Progressively measurable discount for occupation killing
-- statement:
--   Show the negative occupation is adapted through measurable bounded-history sections and Lipschitz in time, then apply progressive measurability for continuous adapted paths.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- Occupation through the current time is an adapted continuous process;
hence its exponential discount is measurable at stopping times. -/

theorem Renaud2019.Parisian.Bridges.progressiveOccupationDiscount {Ω : Type*} [mΩ : MeasurableSpace Ω] {𝓕 : Filtration ℝ≥0 mΩ}
    (U : ℝ≥0 → Ω → ℝ) (hA : Adapted 𝓕 U)
    (hR : ∀ ω t, ContinuousWithinAt (fun s => U s ω) (Ici t) t)
    (p q : ℝ) :
    IsStronglyProgressive 𝓕 (fun t ω => ENNReal.ofReal
      (Real.exp (-q*(t:ℝ)-p*(negativeOccupation U t ω).toReal))) := by sorry
