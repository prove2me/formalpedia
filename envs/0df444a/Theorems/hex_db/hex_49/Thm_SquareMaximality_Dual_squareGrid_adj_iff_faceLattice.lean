-- Prove2me | Theorems.hex_db.hex_49.Thm_SquareMaximality_Dual_squareGrid_adj_iff_faceLattice
-- name    : SquareMaximality.Dual.squareGrid_adj_iff_faceLattice
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:24:05.112084+00:00
-- url     : https://prove2.me/theorems/db49da0b-102e-5fa1-8a0a-123ea8a6afa4
-- title:
--   Dual: square Grid adj iff face Lattice
-- statement:
--   Finite square-grid adjacency is exactly natural lattice adjacency after
--   forgetting coordinate bounds.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L80-L101
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L80-L101

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.squareGrid_adj_iff_faceLattice
    {n : ℕ} (p q : Fin n × Fin n) :
    (squareGrid n).Adj p q ↔
      Boundary.faceLattice.Adj (squareGridCoord n p) (squareGridCoord n q) := by sorry
