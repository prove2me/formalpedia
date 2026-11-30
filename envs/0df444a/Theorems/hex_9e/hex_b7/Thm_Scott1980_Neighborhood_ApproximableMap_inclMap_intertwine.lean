-- Prove2me | Theorems.hex_9e.hex_b7.Thm_Scott1980_Neighborhood_ApproximableMap_inclMap_intertwine
-- name    : Scott1980.Neighborhood.ApproximableMap.inclMap_intertwine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:55:07.516232+00:00
-- url     : https://prove2.me/theorems/9eb78fb9-6c92-54a5-9fda-648c7ce11d22
-- title:
--   Approximable Map: incl Map intertwine
-- statement:
--   The inclusion intertwines `f'` with `f`: `ι ∘ f' = f ∘ ι` (from `relMap_toElementMap_embed`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise411.lean#L124-L128
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise411.lean#L124-L128

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_a6.hex_d2.Def_Scott1980_Neighborhood_Exercise410
import Definitions.hex_43.hex_28.Def_Scott1980_Neighborhood_Exercise411
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.inclMap_intertwine (f : ApproximableMap V V) {a : V.Element} (ha : f.toElementMap a = a)
    (g : (relSystem a).Element) :
    (inclMap a).toElementMap ((relMap f ha).toElementMap g) =
      f.toElementMap ((inclMap a).toElementMap g) := by sorry
