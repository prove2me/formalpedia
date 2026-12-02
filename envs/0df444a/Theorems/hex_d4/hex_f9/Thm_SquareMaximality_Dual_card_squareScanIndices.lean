-- Prove2me | Theorems.hex_d4.hex_f9.Thm_SquareMaximality_Dual_card_squareScanIndices
-- name    : SquareMaximality.Dual.card_squareScanIndices
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:20:13.51019+00:00
-- url     : https://prove2.me/theorems/d4f96ad6-10ce-579f-baab-e4505bf8d9db
-- title:
--   Dual: card square Scan Indices
-- statement:
--   The Dual construction uses the card square Scan Indices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L222-L231
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L222-L231

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.card_squareScanIndices
    (z : Boundary.LatticePoint) {n X Y : ℕ}
    (hx : z.1 + 1 < X) (hy : z.2 + 1 < Y)
    (hX : X ≤ n) (hY : Y ≤ n) :
    (squareScanIndices z hx hy hX hY).card =
      (n - X + 1) * (n - Y + 1) := by sorry
