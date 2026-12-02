-- Prove2me | Theorems.hex_a6.hex_ce.Thm_SquareMaximality_Boundary_map_restrictToUnmarked_copy
-- name    : SquareMaximality.Boundary.map_restrictToUnmarked_copy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:06.224715+00:00
-- url     : https://prove2.me/theorems/a6cea100-c07a-5dab-b037-c12cb2c6f6e4
-- title:
--   Boundary: map restrict To Unmarked copy
-- statement:
--   The Boundary construction uses the map restrict To Unmarked copy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L816-L824
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L816-L824

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.map_restrictToUnmarked_copy {R S : ℕ} {V : Finset LatticePoint}
    {z w : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z w)
    (hall : ∀ u ∈ p.support, u.1 ∈ unmarkedFaces R S V) :
    ((restrictToUnmarked p hall).map (unmarkedFaceHom R S V)).copy
      (by apply Subtype.ext; rfl) (by apply Subtype.ext; rfl) = p := by sorry
