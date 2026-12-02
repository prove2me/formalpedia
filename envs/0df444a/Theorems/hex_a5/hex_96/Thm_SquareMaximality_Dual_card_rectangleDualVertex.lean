-- Prove2me | Theorems.hex_a5.hex_96.Thm_SquareMaximality_Dual_card_rectangleDualVertex
-- name    : SquareMaximality.Dual.card_rectangleDualVertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:18:34.133259+00:00
-- url     : https://prove2.me/theorems/a5967090-57ef-56c5-a5f4-fb02808e7f6d
-- title:
--   Dual: card rectangle Dual Vertex
-- statement:
--   The Dual construction uses the card rectangle Dual Vertex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L252-L254
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L252-L254

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.card_rectangleDualVertex (r s : ℕ) :
    Fintype.card (RectangleDualVertex r s) = (r - 1) * (s - 1) + 1 := by sorry
