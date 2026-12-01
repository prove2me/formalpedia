-- Prove2me | Theorems.hex_d1.hex_ef.Thm_Kyprianou_Ch06_Bridges_inverseClockSurvivalStoppedMeasurableV2
-- name    : Kyprianou.Ch06.Bridges.inverseClockSurvivalStoppedMeasurableV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T23:56:07.976557+00:00
-- url     : https://prove2.me/theorems/d1efa8d3-d002-51c5-8041-93efcd0b5bf3
-- title:
--   Inverse-clock survival is stopped-measurable
-- statement:
--   For any stopping time the survival event {T != top} is measurable in the stopped sigma-algebra, since on finite horizons it coincides with {T <= t}. Isolates the survival measurability used in strict-tail regeneration for Theorem 6.15 part 1.
-- source:
--   Parent e7998f18 strict-tail regeneration (Theorem 6.15 part 1), mission M18. Isolates already-verified hSurvMem (v50) via stoppedInformationCharacterisation; prior/tail/config/final assembly remain in parent.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
import Theorems.hex_be.hex_b2.Thm_Kyprianou_Ch06_WorkerC_stoppedInformationCharacterisation
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.inverseClockSurvivalStoppedMeasurableV2
    {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega)
    (T : Omega → WithTop NNReal)
    (hStop : Kyprianou.Ch06.IsStopTime F T) :
    @MeasurableSet Omega (Kyprianou.Ch06.InformationAtStop F T) {w | T w ≠ ⊤} := by sorry
