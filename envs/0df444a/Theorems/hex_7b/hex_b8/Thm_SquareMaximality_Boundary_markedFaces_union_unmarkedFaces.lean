-- Prove2me | Theorems.hex_7b.hex_b8.Thm_SquareMaximality_Boundary_markedFaces_union_unmarkedFaces
-- name    : SquareMaximality.Boundary.markedFaces_union_unmarkedFaces
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:23:37.111651+00:00
-- url     : https://prove2.me/theorems/7bb82e44-b2b0-5d78-b380-d8fc303cd46c
-- title:
--   Boundary: marked Faces union unmarked Faces
-- statement:
--   The Boundary construction uses the marked Faces union unmarked Faces property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L96-L100
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L96-L100

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.markedFaces_union_unmarkedFaces (R S : ℕ) (V : Finset LatticePoint) :
    markedFaces R S V ∪ unmarkedFaces R S V = faceIndices R S := by sorry
