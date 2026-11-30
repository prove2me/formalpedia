-- Prove2me | Theorems.hex_b7.hex_53.Thm_Kyprianou_Ch06_WorkerC_negativeIrregularIffPositiveContactOccupation
-- name    : Kyprianou.Ch06.WorkerC.negativeIrregularIffPositiveContactOccupation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:59:44.818381+00:00
-- url     : https://prove2.me/theorems/b753c766-eb2a-5bb1-a8fa-045a938e5831
-- title:
--   Negative-half-line irregularity is equivalent to positive probability of positive maximum-contact occupation, using fixed-time duality and Tonelli
-- statement:
--   Negative-half-line irregularity is equivalent to positive probability of positive maximum-contact occupation, using fixed-time duality and Tonelli
-- source:
--   Kyprianou (2006), Theorem 6.8, printed p. 146

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.negativeIrregularIffPositiveContactOccupation
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hDual :
    ∀ t : NNReal, 0 < t →
      Measure.map (fun w =>
        (runningMaximum X t w, runningMaximum X t w - X t w)) P =
      Measure.map (fun w =>
        let b := sInf ((fun s : NNReal => X s w) '' Set.Icc 0 t)
        (X t w - b, -b)) P
    ) :
    IsIrregularFor P X 0 (Set.Iio 0) ↔
      (∃ t : NNReal, 0 < P {w | 0 < (∫ s in Set.Icc (0 : NNReal) t,
        if X s w = runningMaximum X s w
        then (1 : Real) else 0 ∂(Measure.map Real.toNNReal (volume.restrict (Set.Ici (0 : Real)))))}) := by
  sorry
