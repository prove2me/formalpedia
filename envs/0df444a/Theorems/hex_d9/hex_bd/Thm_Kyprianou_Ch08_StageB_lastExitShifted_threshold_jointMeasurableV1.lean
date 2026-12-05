-- Prove2me | Theorems.hex_d9.hex_bd.Thm_Kyprianou_Ch08_StageB_lastExitShifted_threshold_jointMeasurableV1
-- name    : Kyprianou.Ch08.StageB.lastExitShifted_threshold_jointMeasurableV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:16:57.636959+00:00
-- url     : https://prove2.me/theorems/d9bdc13b-3454-529a-9106-1dc86bec7472
-- title:
--   Joint measurability of the calendar threshold of last exit
-- statement:
--   Joint measurability of the calendar threshold of last exit.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Theorems.hex_66.hex_e6.Thm_Kyprianou_Ch08_StageB_lastExitShifted_le_iff_futureNonnegativeV1
import Theorems.hex_d0.hex_3d.Thm_Kyprianou_Ch08_StageB_neverNegative_iff_densePositiveV1
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
open MeasureTheory Set Filter Topology ProbabilityTheory Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.lastExitShifted_threshold_jointMeasurableV1 {Ω : Type*} [MeasurableSpace Ω] (X : ℝ≥0 → Ω → ℝ) (y : ℝ)
    (hJoint : Measurable (fun p : ℝ≥0 × Ω => X p.1 p.2))
    (hRight : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t) :
    MeasurableSet {p : ℝ≥0 × Ω | lastExitShifted X y p.2 ≤ (p.1 : WithTop ℝ≥0)} := by sorry
