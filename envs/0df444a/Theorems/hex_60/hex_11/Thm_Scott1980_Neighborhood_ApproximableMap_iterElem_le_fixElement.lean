-- Prove2me | Theorems.hex_60.hex_11.Thm_Scott1980_Neighborhood_ApproximableMap_iterElem_le_fixElement
-- name    : Scott1980.Neighborhood.ApproximableMap.iterElem_le_fixElement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:54:40.226496+00:00
-- url     : https://prove2.me/theorems/60117842-22c3-55ba-bf69-87eaab393252
-- title:
--   Approximable Map: iter Elem le fix Element
-- statement:
--   `fⁿ(⊥) ⊑ fix(f)`: every approximant lies below the least fixed point.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise411.lean#L49-L51
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise411.lean#L49-L51

import Definitions.hex_23.hex_e1.Def_Scott1980_Neighborhood_Exercise407
import Definitions.hex_a6.hex_d2.Def_Scott1980_Neighborhood_Exercise410
import Definitions.hex_43.hex_28.Def_Scott1980_Neighborhood_Exercise411
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.iterElem_le_fixElement (f : ApproximableMap V V) (n : ℕ) :
    f.iterElem n ≤ f.fixElement := by sorry
