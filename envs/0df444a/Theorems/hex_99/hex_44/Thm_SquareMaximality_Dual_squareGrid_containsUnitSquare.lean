-- Prove2me | Theorems.hex_99.hex_44.Thm_SquareMaximality_Dual_squareGrid_containsUnitSquare
-- name    : SquareMaximality.Dual.squareGrid_containsUnitSquare
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:20:40.902565+00:00
-- url     : https://prove2.me/theorems/9944a4d0-7679-51fd-9594-1036e5d357ee
-- title:
--   Dual: square Grid contains Unit Square
-- statement:
--   Every square-grid vertex away from the left and top sides is the
--   southeast corner of a complete unit square.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L272-L326
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L272-L326

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.squareGrid_containsUnitSquare
    {n : ℕ} (p : Fin n × Fin n)
    (hx : 0 < p.1.1) (hy : p.2.1 + 1 < n) :
    ContainsUnitSquare (squareGrid n) (squareGridCoord n)
      (p.1.1 - 1, p.2.1) := by sorry
