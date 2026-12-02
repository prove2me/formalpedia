-- Prove2me | Theorems.hex_bb.hex_dd.Thm_SquareMaximality_Dual_card_rectangleEdge
-- name    : SquareMaximality.Dual.card_rectangleEdge
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:18:34.182155+00:00
-- url     : https://prove2.me/theorems/bbdd69db-72b8-59d3-ac7e-c891fd4d9165
-- title:
--   Dual: card rectangle Edge
-- statement:
--   The Dual construction uses the card rectangle Edge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L266-L269
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L266-L269

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.card_rectangleEdge (r s : ℕ) :
    Fintype.card (RectangleEdge r s) = (r - 1) * s + r * (s - 1) := by sorry
