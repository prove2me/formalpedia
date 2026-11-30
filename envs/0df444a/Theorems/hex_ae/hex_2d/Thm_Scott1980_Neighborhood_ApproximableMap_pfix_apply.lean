-- Prove2me | Theorems.hex_ae.hex_2d.Thm_Scott1980_Neighborhood_ApproximableMap_pfix_apply
-- name    : Scott1980.Neighborhood.ApproximableMap.pfix_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:04:20.492785+00:00
-- url     : https://prove2.me/theorems/ae2d65ac-c0e7-58e0-9449-90cdcfe9c799
-- title:
--   Approximable Map: pfix apply
-- statement:
--   `pfix τ (x) = !y. τ(x, y)`, the least fixed point of the section at `x`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition54.lean#L59-L61
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition54.lean#L59-L61

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_59.hex_63.Def_Scott1980_Neighborhood_Proposition54
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.pfix_apply (τ : ApproximableMap (prod V V) V) (x : V.Element) :
    (pfix τ).toElementMap x = (section₂ τ x).fixElement := by sorry
