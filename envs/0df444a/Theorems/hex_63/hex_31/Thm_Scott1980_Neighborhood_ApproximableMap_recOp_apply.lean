-- Prove2me | Theorems.hex_63.hex_31.Thm_Scott1980_Neighborhood_ApproximableMap_recOp_apply
-- name    : Scott1980.Neighborhood.ApproximableMap.recOp_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:27:52.653591+00:00
-- url     : https://prove2.me/theorems/63310379-6a89-57f4-8497-c7174a253ea7
-- title:
--   Approximable Map: rec Op apply
-- statement:
--   `recOp τ (g) (x) = τ(x, g(x))`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition54.lean#L69-L73
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition54.lean#L69-L73

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_59.hex_63.Def_Scott1980_Neighborhood_Proposition54
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.recOp_apply (τ : ApproximableMap (prod V V) V) (φ : (funSpace V V).Element) (x : V.Element) :
    (toApproxMap ((recOp τ).toElementMap φ)).toElementMap x
      = τ.toElementMap (pair x ((toApproxMap φ).toElementMap x)) := by sorry
