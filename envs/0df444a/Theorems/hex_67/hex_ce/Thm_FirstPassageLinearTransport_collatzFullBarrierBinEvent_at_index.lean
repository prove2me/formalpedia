-- Prove2me | Theorems.hex_67.hex_ce.Thm_FirstPassageLinearTransport_collatzFullBarrierBinEvent_at_index
-- name    : FirstPassageLinearTransport.collatzFullBarrierBinEvent_at_index
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:39:50.710599+00:00
-- url     : https://prove2.me/theorems/67ceb08a-d8be-4b0d-b68d-acf93d6dd81a
-- title:
--   First Passage Linear Transport: collatz Full Barrier Bin Event at index
-- statement:
--   Every lower-barrier-surviving word belongs to its canonical terminal
--   unit bin.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutDensity.lean#L236-L255
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutDensity.lean#L236-L255

import Definitions.hex_53.hex_77.Def_FirstPassageLinearTransport_TimeoutCore
import Definitions.hex_7d.hex_01.Def_FirstPassageLinearTransport_FiniteBallot
import Definitions.hex_05.hex_ce.Def_FirstPassageLinearTransport_TimeoutDensity
set_option autoImplicit true
open FirstPassageLinearTransport
open scoped BigOperators
noncomputable section

theorem FirstPassageLinearTransport.collatzFullBarrierBinEvent_at_index
    {m : ℕ} {B : ℝ} {v : Fin m → Bool}
    (hsurv : wordSurvivesFrom (-B) collatzLogIncrement m 0 v) :
    collatzFullBarrierBinEvent B (collatzTerminalBinIndex B v) v := by sorry
