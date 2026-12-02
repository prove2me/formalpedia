-- Prove2me | Theorems.hex_73.hex_cc.Thm_SquareMaximality_Dual_verticalRight_eq_none_iff
-- name    : SquareMaximality.Dual.verticalRight_eq_none_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:19:48.183837+00:00
-- url     : https://prove2.me/theorems/73cc0303-e1f5-53d8-9e36-0faf2b6d9d00
-- title:
--   Dual: vertical Right eq none iff
-- statement:
--   Right vertical boundary edges meet the exterior face on the right.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L287-L289
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L287-L289

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.verticalRight_eq_none_iff {r s : ℕ} (e : VerticalEdge r s) :
    verticalRight e = none ↔ ¬e.x.1 + 1 < r := by sorry
