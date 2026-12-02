-- Prove2me | Theorems.hex_95.hex_7b.Thm_SquareMaximality_Boundary_faceWalkStartX_span_le
-- name    : SquareMaximality.Boundary.faceWalkStartX_span_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:46:46.534978+00:00
-- url     : https://prove2.me/theorems/957b6c89-29bd-57b5-93f0-1d2f6e66557f
-- title:
--   Boundary: face Walk Start X span le
-- statement:
--   The Boundary construction uses the face Walk Start X span le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L301-L324
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L301-L324

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.faceWalkStartX_span_le {R S : ℕ}
    {z : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z z) :
    faceWalkStartX p + (spanX (wordOfFaceWalk p) + 1) ≤ R := by sorry
