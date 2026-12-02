-- Prove2me | Theorems.hex_7f.hex_6c.Thm_SquareMaximality_Boundary_fourIminusAdjacency_apply
-- name    : SquareMaximality.Boundary.fourIminusAdjacency_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:26:29.205708+00:00
-- url     : https://prove2.me/theorems/7f6c9308-c604-56ae-b5d7-7dade77c7c36
-- title:
--   Boundary: four Iminus Adjacency apply
-- statement:
--   The Boundary construction uses the four Iminus Adjacency apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L173-L179
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L173-L179

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.fourIminusAdjacency_apply (U : Finset LatticePoint)
    (z w : {p // p ∈ U}) :
    fourIminusAdjacency U z w =
      (if z = w then 4 else 0) -
        (if natManhattanDist z.1 w.1 = 1 then 1 else 0) := by sorry
