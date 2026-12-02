-- Prove2me | Theorems.hex_7f.hex_7c.Thm_SquareMaximality_Dual_card_squareScanShift
-- name    : SquareMaximality.Dual.card_squareScanShift
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T13:20:13.079905+00:00
-- url     : https://prove2.me/theorems/7f7cab13-85e4-52ae-871a-bd769d8d60f8
-- title:
--   Dual: card square Scan Shift
-- statement:
--   The Dual construction uses the card square Scan Shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L160-L163
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/TappBulkGeometry.lean#L160-L163

import Definitions.hex_4f.hex_45.Def_SquareMaximality_Dual_TappSeries
import Definitions.hex_a4.hex_c9.Def_SquareMaximality_Dual_TappBulkGeometry
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual

theorem SquareMaximality.Dual.card_squareScanShift (n X Y : ℕ) :
    Fintype.card (SquareScanShift n X Y) =
      (n - X + 1) * (n - Y + 1) := by sorry
