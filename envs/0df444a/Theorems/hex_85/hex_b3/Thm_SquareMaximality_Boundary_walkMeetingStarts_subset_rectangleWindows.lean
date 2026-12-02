-- Prove2me | Theorems.hex_85.hex_b3.Thm_SquareMaximality_Boundary_walkMeetingStarts_subset_rectangleWindows
-- name    : SquareMaximality.Boundary.walkMeetingStarts_subset_rectangleWindows
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:40:16.449159+00:00
-- url     : https://prove2.me/theorems/85b33115-e678-555c-864a-71b42128890f
-- title:
--   Boundary: walk Meeting Starts subset rectangle Windows
-- statement:
--   A placed walk meeting a marked face determines a primal vacancy window.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L107-L119
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L107-L119

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Definitions.hex_eb.hex_55.Def_SquareMaximality_ClosedWalk_All
import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open ClosedWalk

theorem SquareMaximality.Boundary.walkMeetingStarts_subset_rectangleWindows
    {n : ℕ} (R S : ℕ) (V : Finset LatticePoint) (ω : Word n) :
    walkMeetingStarts R S V ω ⊆
      meetingRectangleWindowStarts R S (spanX ω + 1) (spanY ω + 1) V := by sorry
