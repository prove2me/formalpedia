-- Prove2me | Theorems.hex_58.hex_0e.Thm_SquareMaximality_Dual_halfPlaneWindowToSquareGrid_sw
-- name    : SquareMaximality.Dual.halfPlaneWindowToSquareGrid_sw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:34:18.906606+00:00
-- url     : https://prove2.me/theorems/580e77b4-5315-5aaa-a0a8-e1f132ae78e9
-- title:
--   Dual: half Plane Window To Square Grid sw
-- statement:
--   The translated southwest terminal is the west neighbour of the scan
--   current.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappWindowScan.lean#L94-L104
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappWindowScan.lean#L94-L104

import Definitions.hex_aa.hex_48.Def_SquareMaximality_Dual_Rayleigh
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Definitions.hex_40.hex_3c.Def_SquareMaximality_Dual_TappWindowScan
import Theorems.hex_fa.hex_12.Thm_SquareMaximality_Dual_squareScanCurrent_containsUnitSquare

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.halfPlaneWindowToSquareGrid_sw
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) (d : SquareScanShift n X Y) :
    halfPlaneWindowToSquareGrid z hx hy hX hY d
        (halfPlaneWindowSW z X Y (by omega) (by omega)) =
      unitSquareSWVertex
        (squareScanCurrent_containsUnitSquare z hx hy hX hY d) := by sorry
