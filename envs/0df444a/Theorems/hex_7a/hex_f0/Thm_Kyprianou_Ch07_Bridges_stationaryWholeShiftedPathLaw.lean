-- Prove2me | Theorems.hex_7a.hex_f0.Thm_Kyprianou_Ch07_Bridges_stationaryWholeShiftedPathLaw
-- name    : Kyprianou.Ch07.Bridges.stationaryWholeShiftedPathLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:12:53.160139+00:00
-- url     : https://prove2.me/theorems/7af02e63-106c-5906-a5d2-415120b81060
-- title:
--   Deterministic shifted Lévy path has the full original path law
-- statement:
--   Use the common measurable Lévy representative and the proved deterministic shift theorem. Convert the original and shifted representative to the Chapter 6 predicate and apply the proved full-path law identification from equal time marginals. Common path equality returns the law to the original process without a completeness assumption.
-- source:
--   Kyprianou (2006), Exercise 7.2; deterministic shift and maximal increment.

import Theorems.hex_07.hex_b3.Thm_Kyprianou_Ch06_Bridges_realLevyProcessToLeanLevyAEV1
import Theorems.hex_f7.hex_8f.Thm_Kyprianou_Ch04_shiftedIsLevyProcessV1
import Theorems.hex_42.hex_f0.Thm_Kyprianou_Ch06_WorkerA_publishedLevyToChapterSixSource
import Theorems.hex_59.hex_e0.Thm_Kyprianou_Ch06_Bridges_realSourceWholePathLawEq
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.stationaryWholeShiftedPathLaw {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X) (s : NNReal) :
    P.map (fun w t => X (s + t) w - X s w) = P.map (fun w t => X t w) := by
  sorry
