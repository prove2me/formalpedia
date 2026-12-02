-- Prove2me | Theorems.hex_51.hex_ed.Thm_SquareMaximality_Boundary_trace_walks_real
-- name    : SquareMaximality.Boundary.trace_walks_real
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T11:44:42.552346+00:00
-- url     : https://prove2.me/theorems/51ed16d5-3177-5f34-9404-b77b6c57c3bf
-- title:
--   Boundary: trace walks real
-- statement:
--   Real trace form used directly in the logarithmic determinant series.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L1041-L1052
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/TraceWalks.lean#L1041-L1052

import Definitions.hex_4b.hex_68.Def_SquareMaximality_Boundary_SeriesCharging
import Definitions.hex_75.hex_bf.Def_SquareMaximality_Boundary_TraceWalks
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open ClosedWalk

theorem SquareMaximality.Boundary.trace_walks_real (R S : ℕ) (V : Finset LatticePoint) (n : ℕ) :
    Matrix.trace ((faceGraph (faceIndices R S)).adjMatrix ℝ ^ n) -
      Matrix.trace ((faceGraph (unmarkedFaces R S V)).adjMatrix ℝ ^ n) =
        (closedPlacementCount R S V n : ℝ) := by sorry
