-- Prove2me | Theorems.hex_a3.hex_94.Thm_Kyprianou_Ch06_WorkerA_positiveMarginalsNonnegativePathsOneSidedRegularity
-- name    : Kyprianou.Ch06.WorkerA.positiveMarginalsNonnegativePathsOneSidedRegularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:24:48.020811+00:00
-- url     : https://prove2.me/theorems/a394dd04-cb43-5e47-b38a-beb54ffc09db
-- title:
--   Strict positive marginals and nonnegative paths give one-sided regularity
-- statement:
--   If each positive-time marginal is strictly positive almost surely and paths are almost surely nonnegative at every time, the positive open half-line is regular and the negative open half-line irregular.
-- source:
--   Kyprianou (2006), Exercise 6.1.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.positiveMarginalsNonnegativePathsOneSidedRegularity {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hpos : ∀ t : NNReal, 0 < t → ∀ᵐ w ∂P, 0 < X t w)
    (hnon : ∀ᵐ w ∂P, ∀ t, 0 ≤ X t w) :
    IsRegularFor P X 0 (Ioi 0) ∧ IsIrregularFor P X 0 (Iio 0) := by
  sorry
