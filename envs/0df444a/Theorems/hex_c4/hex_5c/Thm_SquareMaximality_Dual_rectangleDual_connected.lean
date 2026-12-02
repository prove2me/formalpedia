-- Prove2me | Theorems.hex_c4.hex_5c.Thm_SquareMaximality_Dual_rectangleDual_connected
-- name    : SquareMaximality.Dual.rectangleDual_connected
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:21:06.910419+00:00
-- url     : https://prove2.me/theorems/c45c7ad9-5c89-5a01-8f47-732507dba4e6
-- title:
--   Dual: rectangle Dual connected
-- statement:
--   The explicit geometric dual of every nondegenerate rectangle is connected.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L413-L422
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L413-L422

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.rectangleDual_connected
    {r s : ℕ} (_hr : 2 ≤ r) (hs : 2 ≤ s) :
    (rectangleDual r s).Connected := by sorry
