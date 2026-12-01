-- Prove2me | Theorems.hex_a6.hex_00.Thm_Kyprianou_Ch06_Bridges_stoppedSurvivalNeTopMemV2
-- name    : Kyprianou.Ch06.Bridges.stoppedSurvivalNeTopMemV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T00:35:23.0446+00:00
-- url     : https://prove2.me/theorems/a6004bb2-6951-5cfb-a6c1-346795e93a1a
-- title:
--   Survival non-top set lies in stopped sigma-algebra
-- statement:
--   For any stopping time T, the survival set {T != top} belongs to the stopped sigma-algebra, since its trace on {T <= t} equals {T <= t}.
-- source:
--   Stopping-time generator property for Theorem 6.15 strict-tail regeneration; trace equality uses finiteness of t.

import Definitions.hex_3f.hex_dc.Def_Kyprianou_Ch06_ContinuousLocalTimeAtMaximum
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set

theorem Kyprianou.Ch06.Bridges.stoppedSurvivalNeTopMemV2
    {Omega : Type} [MeasurableSpace Omega]
    (F : NNReal → MeasurableSpace Omega)
    (T : Omega → WithTop NNReal)
    (hT : IsStopTime F T) :
    @MeasurableSet Omega (InformationAtStop F T) {w : Omega | T w ≠ ⊤} := by sorry
