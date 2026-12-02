-- Prove2me | Theorems.hex_b0.hex_74.Thm_SquareMaximality_Dual_rectangleDual_boundedFace_reachable_exterior
-- name    : SquareMaximality.Dual.rectangleDual_boundedFace_reachable_exterior
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:20:03.186023+00:00
-- url     : https://prove2.me/theorems/b0741854-22e2-5141-aae8-0e2a816d78ec
-- title:
--   Dual: rectangle Dual bounded Face reachable exterior
-- statement:
--   Every bounded face reaches the exterior by moving down its column.
--
--   Source: https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L380-L410
-- source:
--   https://github.com/novou/square-maximality-palomar/blob/b1d30cdb3334aa7bff7834b22b342393cdc97df8/SquareMaximality/Dual/Rectangle.lean#L380-L410

import Definitions.hex_98.hex_4e.Def_SquareMaximality_Multigraph_All
import Definitions.hex_59.hex_15.Def_SquareMaximality_Dual_Rectangle
set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph

theorem SquareMaximality.Dual.rectangleDual_boundedFace_reachable_exterior
    {r s : ℕ} (hs : 2 ≤ s) (f : BoundedFace r s) :
    (rectangleDual r s).toSimpleGraph.Reachable (some f) none := by sorry
