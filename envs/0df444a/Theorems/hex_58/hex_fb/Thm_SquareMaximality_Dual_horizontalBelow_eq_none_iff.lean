-- Prove2me | Theorems.hex_58.hex_fb.Thm_SquareMaximality_Dual_horizontalBelow_eq_none_iff
-- name    : SquareMaximality.Dual.horizontalBelow_eq_none_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:18:36.717933+00:00
-- url     : https://prove2.me/theorems/58fb1518-88ef-5c98-ac52-4fd821d0dbbf
-- title:
--   Dual: horizontal Below eq none iff
-- statement:
--   Bottom horizontal boundary edges meet the exterior face below.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L272-L274
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L272-L274

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.horizontalBelow_eq_none_iff {r s : ℕ} (e : HorizontalEdge r s) :
    horizontalBelow e = none ↔ e.y.1 = 0 := by sorry
