-- Prove2me | Theorems.hex_49.hex_a5.Thm_Scott1980_Neighborhood_ApproximableMap_relMap_toElementMap_embed
-- name    : Scott1980.Neighborhood.ApproximableMap.relMap_toElementMap_embed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:56:46.984195+00:00
-- url     : https://prove2.me/theorems/49a5e6a4-bd1f-532b-a4e0-21a344d2fd88
-- title:
--   Approximable Map: rel Map to Element Map embed
-- statement:
--   The restriction `f'` has the same action as `f`: `embed a (f'(g)) = f(embed a g)`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise410.lean#L163-L183
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise410.lean#L163-L183

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_a6.hex_d2.Def_Scott1980_Neighborhood_Exercise410
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.relMap_toElementMap_embed (f : ApproximableMap V V) {a : V.Element}
    (ha : f.toElementMap a = a) (g : (relSystem a).Element) :
    embed a ((relMap f ha).toElementMap g) = f.toElementMap (embed a g) := by sorry
