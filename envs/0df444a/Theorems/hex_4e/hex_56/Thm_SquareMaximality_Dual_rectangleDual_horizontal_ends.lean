-- Prove2me | Theorems.hex_4e.hex_56.Thm_SquareMaximality_Dual_rectangleDual_horizontal_ends
-- name    : SquareMaximality.Dual.rectangleDual_horizontal_ends
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:18:34.098288+00:00
-- url     : https://prove2.me/theorems/4e562178-12e1-52ba-b2c6-4fbf7ed2610e
-- title:
--   Dual: rectangle Dual horizontal ends
-- statement:
--   The Dual construction uses the rectangle Dual horizontal ends property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L238-L241
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L238-L241

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.rectangleDual_horizontal_ends {r s : ℕ} (e : HorizontalEdge r s) :
    (rectangleDual r s).ends (.horizontal e) =
      s(horizontalBelow e, horizontalAbove e) := by sorry

attribute [defeq] SquareMaximality.Dual.rectangleDual_horizontal_ends
