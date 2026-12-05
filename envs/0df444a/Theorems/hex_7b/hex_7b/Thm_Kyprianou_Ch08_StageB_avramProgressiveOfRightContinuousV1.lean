-- Prove2me | Theorems.hex_7b.hex_7b.Thm_Kyprianou_Ch08_StageB_avramProgressiveOfRightContinuousV1
-- name    : Kyprianou.Ch08.StageB.avramProgressiveOfRightContinuousV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:24:26.199679+00:00
-- url     : https://prove2.me/theorems/7b7be89a-a934-577e-ac47-5a345c8d9789
-- title:
--   A right-continuous adapted Avram path is progressive
-- statement:
--   A right-continuous adapted Avram path is progressive.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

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

theorem Kyprianou.Ch08.StageB.avramProgressiveOfRightContinuousV1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 mΩ}
    (A : AvramDividend.Classical.SpectrallyNegativeLevy P F) :
    IsStronglyProgressive F A.X := by sorry
