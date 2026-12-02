-- Prove2me | Theorems.hex_da.hex_65.Thm_SquareMaximality_Dual_squareScanIndex_injective
-- name    : SquareMaximality.Dual.squareScanIndex_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:20:41.062025+00:00
-- url     : https://prove2.me/theorems/da65e409-fa09-51d7-b908-7b7e70403010
-- title:
--   Dual: square Scan Index injective
-- statement:
--   Scan indices are distinct because both translation and enumeration are
--   injective.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L214-L220
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L214-L220

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.squareScanIndex_injective
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) :
    Function.Injective (squareScanIndex z hx hy hX hY) := by sorry
