-- Prove2me | Theorems.hex_7d.hex_36.Thm_SquareMaximality_Boundary_walk_charging
-- name    : SquareMaximality.Boundary.walk_charging
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:39:47.40401+00:00
-- url     : https://prove2.me/theorems/7d361e3b-3efb-5e02-835e-ba71322f7119
-- title:
--   Boundary: walk charging
-- statement:
--   Equation `walk-charging`, in the normalized-placement formulation.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L122-L148
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/WalkCharging.lean#L122-L148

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

theorem SquareMaximality.Boundary.walk_charging
    {n : ℕ} (R S : ℕ) (V : Finset LatticePoint) (ω : Word n)
    (hV : V ⊆ grid R S)
    (hinj : SlidingWindowInjection R S (spanX ω + 1) V) :
    (walkMeetingStarts R S V ω).card ≤
      V.card + (spanX ω + 1) * horizontalInternalRunCount R S V +
        (spanY ω + 1) * verticalInternalRunCount R S V := by sorry
