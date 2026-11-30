-- Prove2me | Theorems.hex_a7.hex_55.Thm_Scott1980_Neighborhood_Exercise220_toSet_succMap
-- name    : Scott1980.Neighborhood.Exercise220.toSet_succMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:22:27.838468+00:00
-- url     : https://prove2.me/theorems/a75531fb-9b6b-417f-a211-8c1060e7eb61
-- title:
--   Exercise220: to Set succ Map
-- statement:
--   The Exercise220 construction uses the to Set succ Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise220.lean#L194-L208
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise220.lean#L194-L208

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_d1.hex_56.Def_Scott1980_Neighborhood_Exercise220
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise220
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise220.toSet_succMap (x : powerSet.Element) :
    toSet (succMap.toElementMap x) = succSet (toSet x) := by sorry
