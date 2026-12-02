-- Prove2me | Theorems.hex_ae.hex_0c.Thm_SquareMaximality_Boundary_faceWalk_lowerX_nonneg
-- name    : SquareMaximality.Boundary.faceWalk_lowerX_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:06.350174+00:00
-- url     : https://prove2.me/theorems/ae0cbbc6-c382-5fea-8dc1-64836050692c
-- title:
--   Boundary: face Walk lower X nonneg
-- statement:
--   The Boundary construction uses the face Walk lower X nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L281-L289
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L281-L289

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.faceWalk_lowerX_nonneg {R S : ℕ}
    {z : {q // q ∈ faceIndices R S}}
    (p : (faceGraph (faceIndices R S)).Walk z z) :
    0 ≤ (z.1.1 : ℤ) + walkMinX (wordOfFaceWalk p) := by sorry
