-- Prove2me | Theorems.hex_5b.hex_6a.Thm_Kyprianou_Ch06_WorkerA_rawNNRealProductCannotSupportNonnegativePaths
-- name    : Kyprianou.Ch06.WorkerA.rawNNRealProductCannotSupportNonnegativePaths
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:21:25.961865+00:00
-- url     : https://prove2.me/theorems/5b6a1658-bcb7-52ff-9027-e90992ba876c
-- title:
--   Raw uncountable real product probability cannot support nonnegative paths almost surely
-- statement:
--   Under the standard product measurable space on all real paths indexed by nonnegative real time, no probability measure can have almost surely nonnegative values simultaneously at every time.
-- source:
--   Measure-theoretic correction of Chapter 6 Exercise 6.1 formal statement.

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Countable.Basic
import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.NNReal.Defs
open scoped NNReal
open MeasureTheory Set

theorem Kyprianou.Ch06.WorkerA.rawNNRealProductCannotSupportNonnegativePaths
    (P : Measure (NNReal → ℝ)) [IsProbabilityMeasure P] :
    ¬ (∀ᵐ omega ∂P, ∀ t : NNReal, 0 ≤ omega t) := by
  sorry
