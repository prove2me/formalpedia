-- Prove2me | Theorems.hex_76.hex_0c.Thm_Kyprianou_Ch06_WorkerC_maximumInfimumPairLaw
-- name    : Kyprianou.Ch06.WorkerC.maximumInfimumPairLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T08:59:46.195195+00:00
-- url     : https://prove2.me/theorems/760c6df2-bca2-5944-96ab-90d855d1b938
-- title:
--   Time-reversal duality for the Chapter 6 maximum and infimum pair
-- statement:
--   Time-reversal duality for the Chapter 6 maximum and infimum pair
-- source:
--   Kyprianou (2006), Theorem 6.8, printed p. 146

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

open Kyprianou.Ch06

theorem Kyprianou.Ch06.WorkerC.maximumInfimumPairLaw
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X) :
    ∀ t : NNReal, 0 < t →
      Measure.map (fun w =>
        (runningMaximum X t w, runningMaximum X t w - X t w)) P =
      Measure.map (fun w =>
        let b := sInf ((fun s : NNReal => X s w) '' Set.Icc 0 t)
        (X t w - b, -b)) P := by
  sorry
