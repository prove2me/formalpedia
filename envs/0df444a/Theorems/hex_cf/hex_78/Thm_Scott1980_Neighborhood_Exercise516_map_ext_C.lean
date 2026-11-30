-- Prove2me | Theorems.hex_cf.hex_78.Thm_Scott1980_Neighborhood_Exercise516_map_ext_C
-- name    : Scott1980.Neighborhood.Exercise516.map_ext_C
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:21:25.383276+00:00
-- url     : https://prove2.me/theorems/cf78a1d4-cde0-52e0-98fc-a1a150bbd359
-- title:
--   Exercise516: map ext C
-- statement:
--   Two approximable maps out of `C` agree as soon as they agree on every finite element `σ⊥` and
--   `σ` (Exercise 2.8). This is the workhorse for the map equalities below.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L112-L119
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L112-L119

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise516.map_ext_C {V : NeighborhoodSystem β} {f g : ApproximableMap C V}
    (hbot : ∀ σ, f.toElementMap (strBot σ) = g.toElementMap (strBot σ))
    (helem : ∀ σ, f.toElementMap (strElem σ) = g.toElementMap (strElem σ)) : f = g := by sorry
