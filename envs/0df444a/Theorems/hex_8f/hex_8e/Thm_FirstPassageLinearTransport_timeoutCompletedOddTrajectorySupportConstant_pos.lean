-- Prove2me | Theorems.hex_8f.hex_8e.Thm_FirstPassageLinearTransport_timeoutCompletedOddTrajectorySupportConstant_pos
-- name    : FirstPassageLinearTransport.timeoutCompletedOddTrajectorySupportConstant_pos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:31:42.694038+00:00
-- url     : https://prove2.me/theorems/8f8ead1f-dde9-5da8-a6c7-fa817d10c818
-- title:
--   First Passage Linear Transport: timeout Completed Odd Trajectory Support Constant pos
-- statement:
--   The First Passage Linear Transport construction uses the timeout Completed Odd Trajectory Support Constant pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutTrajectoryProfile.lean#L1187-L1193
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutTrajectoryProfile.lean#L1187-L1193

import Definitions.hex_94.hex_c8.Def_FirstPassageLinearTransport_TimeoutRawClock
import Definitions.hex_8c.hex_30.Def_FirstPassageLinearTransport_TimeoutTrajectoryProfile
set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section

theorem FirstPassageLinearTransport.timeoutCompletedOddTrajectorySupportConstant_pos
    (P : TimeoutHighRunData) (C : ℝ) :
    0 < timeoutCompletedOddTrajectorySupportConstant P C := by sorry
