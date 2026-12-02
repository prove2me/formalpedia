-- Prove2me | Theorems.hex_4f.hex_31.Thm_SquareMaximality_Boundary_trace_adjMatrix_pow_real_eq_closedFaceWalkCount
-- name    : SquareMaximality.Boundary.trace_adjMatrix_pow_real_eq_closedFaceWalkCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:26:31.581102+00:00
-- url     : https://prove2.me/theorems/4f316cc8-af72-54cc-b048-14aee734753f
-- title:
--   Boundary: trace adj Matrix pow real eq closed Face Walk Count
-- statement:
--   Real-valued form used by the logarithmic determinant expansion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L205-L212
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L205-L212

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.trace_adjMatrix_pow_real_eq_closedFaceWalkCount
    (U : Finset LatticePoint) (n : ℕ) :
    Matrix.trace ((faceGraph U).adjMatrix ℝ ^ n) = (closedFaceWalkCount U n : ℝ) := by sorry
