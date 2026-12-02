-- Prove2me | Theorems.hex_b9.hex_d5.Thm_SquareMaximality_Boundary_det_fourIminusAdjacency_empty
-- name    : SquareMaximality.Boundary.det_fourIminusAdjacency_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:21:43.308998+00:00
-- url     : https://prove2.me/theorems/b9d50274-2c98-5851-b1af-bce94d33f1b6
-- title:
--   Boundary: det four Iminus Adjacency empty
-- statement:
--   The paper's empty-determinant convention is the standard Lean determinant
--   on the empty index type.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L183-L186
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L183-L186

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.det_fourIminusAdjacency_empty :
    Matrix.det (fourIminusAdjacency (∅ : Finset LatticePoint)) = 1 := by sorry
