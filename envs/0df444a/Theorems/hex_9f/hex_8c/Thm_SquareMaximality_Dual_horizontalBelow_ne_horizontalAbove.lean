-- Prove2me | Theorems.hex_9f.hex_8c.Thm_SquareMaximality_Dual_horizontalBelow_ne_horizontalAbove
-- name    : SquareMaximality.Dual.horizontalBelow_ne_horizontalAbove
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:19:48.937524+00:00
-- url     : https://prove2.me/theorems/9f8c5c98-37b4-5996-bc37-2c6910c95930
-- title:
--   Dual: horizontal Below ne horizontal Above
-- statement:
--   The Dual construction uses the horizontal Below ne horizontal Above property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L291-L306
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L291-L306

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.horizontalBelow_ne_horizontalAbove
    {r s : ℕ} (hs : 2 ≤ s) (e : HorizontalEdge r s) :
    horizontalBelow e ≠ horizontalAbove e := by sorry
