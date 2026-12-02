-- Prove2me | Theorems.hex_79.hex_c9.Thm_SquareMaximality_Boundary_wordOfFaceWalk_vector
-- name    : SquareMaximality.Boundary.wordOfFaceWalk_vector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:06.314467+00:00
-- url     : https://prove2.me/theorems/79c948d8-2303-5d61-ac68-308c327ba8d9
-- title:
--   Boundary: word Of Face Walk vector
-- statement:
--   The Boundary construction uses the word Of Face Walk vector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L62-L68
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L62-L68

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.wordOfFaceWalk_vector {U : Finset LatticePoint}
    {z w : {p // p ∈ U}} (p : (faceGraph U).Walk z w)
    (i : Fin p.length) :
    (wordOfFaceWalk p i).vector =
      latticePointToPoint (p.getVert (i.1 + 1)).1 -
        latticePointToPoint (p.getVert i).1 := by sorry
