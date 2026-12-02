-- Prove2me | Theorems.hex_6a.hex_07.Thm_SquareMaximality_Dual_tauRect_le_scan_product
-- name    : SquareMaximality.Dual.tauRect_le_scan_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T15:14:11.005978+00:00
-- url     : https://prove2.me/theorems/6a070214-de17-5eaa-9212-cfc760eaf439
-- title:
--   Dual: tau Rect le scan product
-- statement:
--   Finite marked-factor estimate behind the bulk contradiction.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulk.lean#L52-L97
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulk.lean#L52-L97

import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
import Definitions.hex_52.hex_b1.Def_SquareMaximality_Rectangle_Bulk
import Definitions.hex_9f.hex_60.Def_SquareMaximality_Dual_TappBulk
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Filter
open scoped Topology BigOperators
noncomputable section

theorem SquareMaximality.Dual.tauRect_le_scan_product
    (z : Boundary.LatticePoint) {X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y) {M : ℝ}
    (hfour : SquarePrefixMultiplierUpperBound 4)
    (hscan : SquareScanMultiplierUpperBound z X Y hx hy M)
    {n : ℕ} (hX : X ≤ n) (hY : Y ≤ n) :
    (tauRect n n : ℝ) ≤
      M ^ ((n - X + 1) * (n - Y + 1)) *
        4 ^ (n * n - (n - X + 1) * (n - Y + 1)) := by sorry
