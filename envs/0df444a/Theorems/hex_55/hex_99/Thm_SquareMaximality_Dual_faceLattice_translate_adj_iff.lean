-- Prove2me | Theorems.hex_55.hex_99.Thm_SquareMaximality_Dual_faceLattice_translate_adj_iff
-- name    : SquareMaximality.Dual.faceLattice_translate_adj_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:24:02.408075+00:00
-- url     : https://prove2.me/theorems/5599bd6a-f307-5447-a0d2-c0a5d5e148e9
-- title:
--   Dual: face Lattice translate adj iff
-- statement:
--   Translating both endpoints preserves natural square-lattice
--   adjacency.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L36-L42
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L36-L42

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.faceLattice_translate_adj_iff
    (u v : Boundary.LatticePoint) (dx dy : ℕ) :
    Boundary.faceLattice.Adj (u.1 + dx, u.2 + dy)
        (v.1 + dx, v.2 + dy) ↔
      Boundary.faceLattice.Adj u v := by sorry
