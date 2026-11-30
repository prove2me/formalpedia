-- Prove2me | Theorems.hex_95.hex_5c.Thm_Scott1980_Neighborhood_fixMap_toElementMap_principal
-- name    : Scott1980.Neighborhood.fixMap_toElementMap_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:43:59.428839+00:00
-- url     : https://prove2.me/theorems/955cd5ff-d481-5a56-ae2a-5e9e9412b2cc
-- title:
--   Neighborhood: fix Map to Element Map principal
-- statement:
--   On a finite element `↑F`, `fix` returns `fix(↑F)` (the least fixed point of the least map of
--   `F`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L242-L246
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L242-L246

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open ApproximableMap

theorem Scott1980.Neighborhood.fixMap_toElementMap_principal (V : NeighborhoodSystem α)
    {W : Set (ApproximableMap V V)} (hW : (funSpace V V).mem W) :
    (fixMap V).toElementMap ((funSpace V V).principal hW) =
      (toApproxMap ((funSpace V V).principal hW)).fixElement := by sorry
