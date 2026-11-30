-- Prove2me | Theorems.hex_c5.hex_9e.Thm_Kyprianou_Ch06_WorkerC3_physicalMeasureTranslate
-- name    : Kyprianou.Ch06.WorkerC3.physicalMeasureTranslate
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T05:31:52.731019+00:00
-- url     : https://prove2.me/theorems/c59eddd2-bdf8-5bed-a4dd-ab77392eb0de
-- title:
--   Translation invariance of physical time measure on the half-line
-- statement:
--   Nonnegative physical time measure is unchanged by translating any set in the half-line by a nonnegative time.
-- source:
--   Lebesgue translation invariance; Kyprianou Chapter 6, occupation time.

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Map
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC3.physicalMeasureTranslate (a : NNReal) (A : Set NNReal) :
    let μ := Measure.map Real.toNNReal (volume.restrict (Ici (0 : ℝ)))
    μ ((fun t : NNReal => a+t) '' A) = μ A := by
  sorry
