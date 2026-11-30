-- Prove2me | Theorems.hex_a6.hex_76.Thm_Kyprianou_Ch06_WorkerC_physicalTimeMeasureInterval
-- name    : Kyprianou.Ch06.WorkerC.physicalTimeMeasureInterval
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:31:56.70286+00:00
-- url     : https://prove2.me/theorems/a676beab-9341-5d7c-a97d-81393f10843d
-- title:
--   Positive physical-time measure of chronological intervals
-- statement:
--   The pushforward of nonnegative real Lebesgue measure under conversion to nonnegative reals assigns the usual interval lengths to closed initial intervals and half-open intervals.
-- source:
--   Kyprianou Chapter 6, occupation time

import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- The pushed-forward positive real Lebesgue measure has ordinary length
on nonnegative chronological intervals. -/

theorem Kyprianou.Ch06.WorkerC.physicalTimeMeasureInterval (a b : NNReal) (hab : a ≤ b) :
    let V := Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real)))
    V (Icc 0 b) = ENNReal.ofReal (b : Real) ∧
    V (Ioc a b) = ENNReal.ofReal ((b : Real)-(a : Real)) := by
  sorry
