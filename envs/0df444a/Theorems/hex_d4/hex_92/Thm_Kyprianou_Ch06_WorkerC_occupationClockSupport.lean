-- Prove2me | Theorems.hex_d4.hex_92.Thm_Kyprianou_Ch06_WorkerC_occupationClockSupport
-- name    : Kyprianou.Ch06.WorkerC.occupationClockSupport
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:19:35.318938+00:00
-- url     : https://prove2.me/theorems/d492a83b-f8a8-5172-8ed1-d3644c09ca16
-- title:
--   Maximum occupation clock has exact contact support under lower irregularity
-- statement:
--   Under lower irregularity, a continuous cumulative maximum occupation clock has the required Stieltjes support equal to the closure of the maximum contact times, and is strictly positive at every strictly positive horizon almost surely.
-- source:
--   Kyprianou Chapter 6, Theorem 6.8

import Theorems.hex_92.hex_04.Thm_Kyprianou_Ch06_WorkerC_occupationStieltjesMeasure
import Theorems.hex_e7.hex_e5.Thm_Kyprianou_Ch06_WorkerC_maximumContactJointVersion
import Theorems.hex_bc.hex_a0.Thm_Kyprianou_Ch06_WorkerC3_positiveOccupationAllContactWindows
import Theorems.hex_65.hex_b8.Thm_Kyprianou_Ch06_WorkerC3_negativeIrregularPositiveOccupationEveryHorizon
import Mathlib.MeasureTheory.Measure.Support
open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology
open Kyprianou.Ch06
set_option autoImplicit false

/-- Under lower irregularity, physical maximum occupation has exactly
the required maximum-contact support and is nontrivial. -/

theorem Kyprianou.Ch06.WorkerC.occupationClockSupport {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (hirr : IsIrregularFor P X 0 (Iio 0))
    (A : NNReal → Omega → NNReal)
    (hA : ∀ w, A 0 w = 0 ∧ Monotone (fun t => A t w) ∧ Continuous (fun t => A t w))
    (hOcc : ∀ᵐ w ∂P, ∀ t, (A t w : ENNReal) =
      (Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))
        (MaximumContactTimes X w ∩ Icc 0 t)) :
    (∀ᵐ w ∂P, HasLocalTimeSupportAtMaximum X A w) ∧
      (∀ᵐ w ∂P, ∀ t : NNReal, 0 < t → 0 < A t w) := by
  sorry
