-- Prove2me | Theorems.hex_90.hex_36.Thm_Scott1980_Neighborhood_Exercise220_toSet_predMap
-- name    : Scott1980.Neighborhood.Exercise220.toSet_predMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:22:09.626887+00:00
-- url     : https://prove2.me/theorems/9036e324-f0b1-57f5-ad07-12c192f91300
-- title:
--   Exercise220: to Set pred Map
-- statement:
--   The Exercise220 construction uses the to Set pred Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise220.lean#L210-L225
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise220.lean#L210-L225

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_d1.hex_56.Def_Scott1980_Neighborhood_Exercise220
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise220
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise220.toSet_predMap (x : powerSet.Element) :
    toSet (predMap.toElementMap x) = predSet (toSet x) := by sorry
