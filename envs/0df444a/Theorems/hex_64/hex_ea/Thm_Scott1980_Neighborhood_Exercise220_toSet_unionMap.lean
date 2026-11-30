-- Prove2me | Theorems.hex_64.hex_ea.Thm_Scott1980_Neighborhood_Exercise220_toSet_unionMap
-- name    : Scott1980.Neighborhood.Exercise220.toSet_unionMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:26:45.701216+00:00
-- url     : https://prove2.me/theorems/64ea6e5a-71c0-590a-951e-e70a891cddb9
-- title:
--   Exercise220: to Set union Map
-- statement:
--   The Exercise220 construction uses the to Set union Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise220.lean#L260-L275
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise220.lean#L260-L275

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_d1.hex_56.Def_Scott1980_Neighborhood_Exercise220
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise220
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise220.toSet_unionMap (x y : powerSet.Element) :
    toSet (unionMap.toElementMap₂ x y) = toSet x ∪ toSet y := by sorry
