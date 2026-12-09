-- Prove2me | Theorems.hex_4f.hex_64.Thm_Renaud2019_Parisian_Bridges_m4JointPolicyOccupationWeight
-- name    : Renaud2019.Parisian.Bridges.m4JointPolicyOccupationWeight
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T03:06:29.793006+00:00
-- url     : https://prove2.me/theorems/4f64b4c1-6993-5ac7-9e16-dde736ddad70
-- title:
--   Joint policy occupation weight
-- statement:
--   The occupation weight is jointly measurable for a merely jointly measurable reserve process. This supports Fatou on sample × dividend level without relying on right-continuity of the pre-payment reserve.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

/-- The occupation weight is jointly measurable for a merely jointly
measurable reserve process. This supports Fatou on sample × dividend
level without relying on right-continuity of the pre-payment reserve. -/

theorem Renaud2019.Parisian.Bridges.m4JointPolicyOccupationWeight {Ω : Type*} [MeasurableSpace Ω] (U : ℝ≥0 → Ω → ℝ)
    (hU : Measurable (Function.uncurry U)) (p q : ℝ) :
    Measurable (fun z : ℝ≥0 × Ω => ENNReal.ofReal
      (Real.exp (-q*(z.1:ℝ)-p*(negativeOccupation U z.1 z.2).toReal))) := by sorry
