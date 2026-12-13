-- Prove2me | Theorems.hex_d4.hex_fe.Thm_AdaptiveRefresh_Main_Reduction_expanderLoop_clippedAtCallback
-- name    : AdaptiveRefresh.Main.Reduction.expanderLoop_clippedAtCallback
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-13T00:45:16.165934+00:00
-- url     : https://prove2.me/theorems/d4fef1d4-79c9-5fb9-8da8-d09f0a4f6d73
-- title:
--   Execute a clipped expander child at the callback
-- statement:
--   A clipped child runs the exact storage branch with the expected graph and resource bounds.
-- source:
--   https://arxiv.org/pdf/2612.15095#page=7

import Definitions.hex_8f.hex_da.Def_AdaptiveRefresh_Main_ExpanderLoopState
set_option autoImplicit false

open MeasureTheory Filter VehicleRoutingSurvey.Routing
open scoped ENNReal BigOperators Topology

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem AdaptiveRefresh.Main.Reduction.expanderLoop_clippedAtCallback {x : ExpanderLoopInput} {p : ExpanderLoopPhase x}
    {tapes : x.Tapes} (mode : p.sampled = true)
    (valid : ValidGraph x.n p.birth) (unit : UnweightedInput p.birth) (eta : 0 < x.eta)
    (clipped : budgetSamplingRate x.childStrength p.birth.length x.eta
      (initialMaxDegree x.n p.birth) = 1)
    (opened : (p.child tapes).done = false) (live : (p.child tapes).machine.halted = false)
    (yielded : p.program[(p.child tapes).machine.pc]? = some .yield) :
    (readOutput (p.child tapes).machine).Perm (p.child tapes).G ∧
      ¬expanderCoordinatorClippedTarget x.D x.q x.strength <
        schedulerChildEntry p.entry p.program ((p.child tapes).machine.pc + 1) := by sorry
