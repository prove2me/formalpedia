-- Prove2me | Theorems.hex_8a.hex_0e.Thm_Kyprianou_Ch06_WorkerC_closedEntranceZeroOneComplete
-- name    : Kyprianou.Ch06.WorkerC.closedEntranceZeroOneComplete
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:52:33.872177+00:00
-- url     : https://prove2.me/theorems/8a0e0d34-276a-5b3c-aa10-f46693a69f71
-- title:
--   Closed positive entrance regularity is zero-one on complete probability spaces
-- statement:
--   A real Levy process on a complete probability space is either regular or irregular for the closed positive half-line.
-- source:
--   Kyprianou (2006), Definition 6.1 and Theorem 6.10; Chapter 5 singleton-hit regularity.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06

/-- Closed positive-half-line regularity is a zero-one event on a complete
probability space, using the open-half-line and singleton-hit laws. -/

theorem Kyprianou.Ch06.WorkerC.closedEntranceZeroOneComplete {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P] [P.IsComplete]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X) :
    IsRegularFor P X 0 (Ici 0) ∨ IsIrregularFor P X 0 (Ici 0) := by
  sorry
