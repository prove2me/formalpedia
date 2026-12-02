-- Prove2me | Theorems.hex_78.hex_ec.Thm_SquareMaximality_Dual_rectangleDual_vertical_ends
-- name    : SquareMaximality.Dual.rectangleDual_vertical_ends
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:18:34.101364+00:00
-- url     : https://prove2.me/theorems/78ec90bf-76b6-507f-a8d6-6801479b8a14
-- title:
--   Dual: rectangle Dual vertical ends
-- statement:
--   The Dual construction uses the rectangle Dual vertical ends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L243-L246
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L243-L246

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.rectangleDual_vertical_ends {r s : ℕ} (e : VerticalEdge r s) :
    (rectangleDual r s).ends (.vertical e) =
      s(verticalLeft e, verticalRight e) := by sorry

attribute [defeq] SquareMaximality.Dual.rectangleDual_vertical_ends
