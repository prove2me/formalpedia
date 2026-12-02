-- Prove2me | Theorems.hex_96.hex_46.Thm_SquareMaximality_Boundary_closedFaceWalkCount_eq_unmarked_add_closedPlacementCount
-- name    : SquareMaximality.Boundary.closedFaceWalkCount_eq_unmarked_add_closedPlacementCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:08.271201+00:00
-- url     : https://prove2.me/theorems/9646c25d-209b-5df3-bdf0-71487e4a9646
-- title:
--   Boundary: closed Face Walk Count eq unmarked add closed Placement Count
-- statement:
--   Exact finite partition form of equation `trace-walks`: every rooted
--   closed walk in the full face rectangle either stays in the unmarked induced
--   graph or has one unique closed-word/lower-left-placement representation that
--   meets a marked face.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L1008-L1019
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L1008-L1019

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.closedFaceWalkCount_eq_unmarked_add_closedPlacementCount
    (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :
    closedFaceWalkCount (faceIndices R S) n =
      closedFaceWalkCount (unmarkedFaces R S V) n +
        closedPlacementCount R S V n := by sorry
