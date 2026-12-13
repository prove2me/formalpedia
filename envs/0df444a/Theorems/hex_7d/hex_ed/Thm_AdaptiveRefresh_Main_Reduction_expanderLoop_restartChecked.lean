-- Prove2me | Theorems.hex_7d.hex_ed.Thm_AdaptiveRefresh_Main_Reduction_expanderLoop_restartChecked
-- name    : AdaptiveRefresh.Main.Reduction.expanderLoop_restartChecked
-- status  : Proved
-- author  : @diandian
-- created : 2026-12-13T01:03:43.027497+00:00
-- url     : https://prove2.me/theorems/7dede57f-036a-5931-8f3f-3a0f5dbc87f4
-- title:
--   Preserve the expander execution invariant through a phase restart
-- statement:
--   Retire the current child, export its live graph, and restart with a fresh tape while preserving the run invariant.
-- source:
--   https://arxiv.org/pdf/2612.15095#page=7

import Definitions.hex_8f.hex_da.Def_AdaptiveRefresh_Main_ExpanderLoopState
set_option autoImplicit false

open MeasureTheory Filter VehicleRoutingSurvey.Routing
open scoped ENNReal BigOperators Topology

open AdaptiveRefresh.Main AdaptiveRefresh.Main.Reduction

theorem AdaptiveRefresh.Main.Reduction.expanderLoop_restartChecked {x : ExpanderLoopInput} {rates : ExpanderLoopRates x}
    {tapes : x.Tapes} {tick firstWork id mounted dispatchTicks : ℕ}
    {p q : ExpanderLoopPhase x} {stores : List (Bool × ℕ)}
    (clean : x.clean tapes) (eta : 0 < x.eta)
    (ready : ExpanderLoopReady x tapes tick firstWork p)
    (runState : ExpanderRunInvariant rates tapes tick firstWork p)
    (deletion : ExpanderLoopDeletion x tapes tick firstWork id)
    (a : ExpanderLoopActivation x tapes tick id p q mounted stores)
    (d : ExpanderLoopDecision x (x.run tapes q.callbackTick).1 (x.run tapes (q.callbackTick+dispatchTicks)).1
      dispatchTicks (q.retires (x.run tapes q.callbackTick).1))
    (tapeAtDispatch : (x.run tapes (q.callbackTick+dispatchTicks)).2 = (x.run tapes q.callbackTick).2)
    (dispatch : dispatchTicks ≤ 10) (retired : q.retires (x.run tapes q.callbackTick).1) :
    ∃ finish next, q.callbackTick+dispatchTicks ≤ finish ∧
      (x.run tapes finish).1.G = (x.run tapes (tick+1)).1.G ∧
      ExpanderLoopReady x tapes finish firstWork next ∧ ExpanderRunInvariant rates tapes finish firstWork next := by sorry
