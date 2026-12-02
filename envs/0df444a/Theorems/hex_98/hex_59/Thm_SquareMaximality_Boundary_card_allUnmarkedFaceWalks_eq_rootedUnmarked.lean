-- Prove2me | Theorems.hex_98.hex_59.Thm_SquareMaximality_Boundary_card_allUnmarkedFaceWalks_eq_rootedUnmarked
-- name    : SquareMaximality.Boundary.card_allUnmarkedFaceWalks_eq_rootedUnmarked
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:27.063637+00:00
-- url     : https://prove2.me/theorems/98595acf-4b50-53f6-979e-efa752b97af0
-- title:
--   Boundary: card all Unmarked Face Walks eq rooted Unmarked
-- statement:
--   The Boundary construction uses the card all Unmarked Face Walks eq rooted Unmarked property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L905-L916
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L905-L916

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.card_allUnmarkedFaceWalks_eq_rootedUnmarked {R S n : ℕ}
    (V : Finset LatticePoint) :
    Fintype.card (AllUnmarkedFaceWalks R S V n) =
      Fintype.card (RootedFaceWalks (unmarkedFaces R S V) n) := by sorry
