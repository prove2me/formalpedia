-- Prove2me | Theorems.hex_79.hex_8c.Thm_SquareMaximality_Boundary_faceGraph_adj_iff
-- name    : SquareMaximality.Boundary.faceGraph_adj_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:21:40.073058+00:00
-- url     : https://prove2.me/theorems/798c64e5-d711-5bfb-a132-64c2ae3d7639
-- title:
--   Boundary: face Graph adj iff
-- statement:
--   The Boundary construction uses the face Graph adj iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L161-L164
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L161-L164

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.faceGraph_adj_iff {U : Finset LatticePoint}
    (z w : {p // p ∈ U}) :
    (faceGraph U).Adj z w ↔ natManhattanDist z.1 w.1 = 1 := by sorry
