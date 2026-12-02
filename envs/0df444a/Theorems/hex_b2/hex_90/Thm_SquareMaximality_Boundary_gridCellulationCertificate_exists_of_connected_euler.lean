-- Prove2me | Theorems.hex_b2.hex_90.Thm_SquareMaximality_Boundary_gridCellulationCertificate_exists_of_connected_euler
-- name    : SquareMaximality.Boundary.gridCellulationCertificate_exists_of_connected_euler
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:27:34.114769+00:00
-- url     : https://prove2.me/theorems/b2903602-615a-5a20-a65b-29820b65f02f
-- title:
--   Boundary: grid Cellulation Certificate exists of connected euler
-- statement:
--   Proposition-valued form of
--   `gridCellulationCertificateOfConnectedEuler`.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Cellulation.lean#L649-L657
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Boundary/Cellulation.lean#L649-L657

import Definitions.hex_01.hex_47.Def_SquareMaximality_Boundary_MarkedCount
import Definitions.hex_a5.hex_b5.Def_SquareMaximality_Boundary_Cellulation
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Multigraph
noncomputable section

theorem SquareMaximality.Boundary.gridCellulationCertificate_exists_of_connected_euler
    {R S : ℕ} {V : Finset LatticePoint}
    (hconn : (occupiedGridMultigraph R S V).Connected)
    (heuler :
      (occupiedVertices R S V).card + (unmarkedFaces R S V).card =
        (horizontalOccupiedEdges R S V).card +
          (verticalOccupiedEdges R S V).card + 1) :
    Nonempty (GridCellulationCertificate R S V) := by sorry
