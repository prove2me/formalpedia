-- Prove2me | Theorems.hex_ab.hex_f7.Thm_SquareMaximality_Boundary_trace_adjMatrix_pow_eq_closedFaceWalkCount
-- name    : SquareMaximality.Boundary.trace_adjMatrix_pow_eq_closedFaceWalkCount
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:26:31.150913+00:00
-- url     : https://prove2.me/theorems/abf7d557-d8e7-5e18-9442-f837e7537859
-- title:
--   Boundary: trace adj Matrix pow eq closed Face Walk Count
-- statement:
--   The trace of an adjacency power counts rooted closed walks.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L195-L202
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Faces.lean#L195-L202

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows

theorem SquareMaximality.Boundary.trace_adjMatrix_pow_eq_closedFaceWalkCount
    (U : Finset LatticePoint) (n : ℕ) :
    Matrix.trace ((faceGraph U).adjMatrix ℕ ^ n) = closedFaceWalkCount U n := by sorry
