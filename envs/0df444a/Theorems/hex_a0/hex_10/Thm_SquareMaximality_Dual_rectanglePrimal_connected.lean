-- Prove2me | Theorems.hex_a0.hex_10.Thm_SquareMaximality_Dual_rectanglePrimal_connected
-- name    : SquareMaximality.Dual.rectanglePrimal_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:51.217836+00:00
-- url     : https://prove2.me/theorems/a01015d6-0bc9-595b-b116-603f690f3fa9
-- title:
--   Dual: rectangle Primal connected
-- statement:
--   Positive rectangular primal grids are connected.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L193-L201
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L193-L201

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.rectanglePrimal_connected
    {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (rectanglePrimal r s).Connected := by sorry
