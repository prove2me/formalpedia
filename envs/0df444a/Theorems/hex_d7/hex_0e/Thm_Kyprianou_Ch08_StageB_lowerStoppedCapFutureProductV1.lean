-- Prove2me | Theorems.hex_d7.hex_0e.Thm_Kyprianou_Ch08_StageB_lowerStoppedCapFutureProductV1
-- name    : Kyprianou.Ch08.StageB.lowerStoppedCapFutureProductV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:30:10.539908+00:00
-- url     : https://prove2.me/theorems/d70ec94d-3b96-5925-b7c5-a1973b73e5ba
-- title:
--   Stopped cap product with the finite after-downcrossing event
-- statement:
--   Stopped cap product with the finite after-downcrossing event.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Theorems.hex_7b.hex_7b.Thm_Kyprianou_Ch08_StageB_avramProgressiveOfRightContinuousV1
import Theorems.hex_77.hex_f6.Thm_Kyprianou_Ch08_StageB_p2m810_finite_stopped_parameter_future_product
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.lowerStoppedCapFutureProductV1 {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (A : AvramDividend.Classical.SpectrallyNegativeLevy P F)
    (τ : Ω → WithTop ℝ≥0) (hτ : MeasureTheory.IsStoppingTime F τ) (y : ℝ) (n : ℝ≥0) :
    let E := {w | τ w ≤ (n : WithTop ℝ≥0)}
    let r : Ω → ℝ≥0 := fun w => (min (τ w) (n : WithTop ℝ≥0)).untopA
    let S : Ω → ℝ≥0 × ℝ := fun w => (r w, y+A.X (r w) w)
    let U : Ω → (ℝ≥0 → ℝ) := fun w t => A.X (r w+t) w-A.X (r w) w
    let V : Ω → (ℝ≥0 → ℝ) := fun w t => A.X t w
    MeasurableSet E ∧ Measurable S ∧ Measurable U ∧ Measurable V ∧
      (P.restrict E).map (fun w => (S w,U w)) =
        ((P.restrict E).map S).prod (P.map V) := by sorry
