-- Prove2me | Theorems.hex_53.hex_46.Thm_SquareMaximality_Boundary_card_fullFaceWalks_eq_unmarked_add_meeting
-- name    : SquareMaximality.Boundary.card_fullFaceWalks_eq_unmarked_add_meeting
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:27.789668+00:00
-- url     : https://prove2.me/theorems/53467d32-a284-5a1e-8d82-bf7d49211f4b
-- title:
--   Boundary: card full Face Walks eq unmarked add meeting
-- statement:
--   The Boundary construction uses the card full Face Walks eq unmarked add meeting property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L985-L1002
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L985-L1002

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.card_fullFaceWalks_eq_unmarked_add_meeting
    (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :
    Fintype.card (RootedFaceWalks (faceIndices R S) n) =
      Fintype.card (RootedFaceWalks (unmarkedFaces R S V) n) +
        Fintype.card (MarkedMeetingFaceWalks R S V n) := by sorry
