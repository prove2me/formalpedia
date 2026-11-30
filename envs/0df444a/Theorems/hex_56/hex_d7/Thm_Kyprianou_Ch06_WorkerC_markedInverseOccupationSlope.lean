-- Prove2me | Theorems.hex_56.hex_d7.Thm_Kyprianou_Ch06_WorkerC_markedInverseOccupationSlope
-- name    : Kyprianou.Ch06.WorkerC.markedInverseOccupationSlope
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:54:38.947493+00:00
-- url     : https://prove2.me/theorems/56d783b2-0f16-5659-a3c9-458da676388a
-- title:
--   Marked local-time inverse slope and zero occupation coefficient
-- statement:
--   In the exponential-mark local-time case the occupation identity forces zero coefficient, and the inverse vanishes on a positive initial interval almost surely.
-- source:
--   Kyprianou (2006), Definition 6.1, Corollary 6.11.

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.markedInverseOccupationSlope {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (L : NNReal → Omega → NNReal) (a : NNReal)
    (hMark : IsIndependentlyMarkedMaximumClock P X L)
    (hOccupation : ∀ᵐ w ∂P, ∀ t : NNReal,
      (∫ s in Icc (0 : NNReal) t,
        if X s w = runningMaximum X s w then (1 : Real) else 0
          ∂(Measure.map Real.toNNReal (volume.restrict (Ici (0 : Real))))) =
            (a : Real) * (L t w : Real)) :
    ∀ᵐ w ∂P, Tendsto (fun t : NNReal =>
      (inverseLocalTime L t w).untopD 0 / t)
      (nhdsWithin 0 (Ioi 0)) (nhds a) := by
  sorry
