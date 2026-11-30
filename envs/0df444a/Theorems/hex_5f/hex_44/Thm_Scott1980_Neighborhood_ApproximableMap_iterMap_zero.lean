-- Prove2me | Theorems.hex_5f.hex_44.Thm_Scott1980_Neighborhood_ApproximableMap_iterMap_zero
-- name    : Scott1980.Neighborhood.ApproximableMap.iterMap_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:43:07.831651+00:00
-- url     : https://prove2.me/theorems/5f447b24-27e0-57c8-837b-9d0b5d3bad61
-- title:
--   Approximable Map: iter Map zero
-- statement:
--   The Approximable Map construction uses the iter Map zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L56-L56
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem41.lean#L56-L56

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.iterMap_zero (f : ApproximableMap V V) : f.iterMap 0 = idMap V := by sorry

attribute [defeq] Scott1980.Neighborhood.ApproximableMap.iterMap_zero
