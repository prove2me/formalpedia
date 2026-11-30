-- Prove2me | Theorems.hex_76.hex_7e.Thm_Scott1980_Neighborhood_Exercise220_mem_predSet
-- name    : Scott1980.Neighborhood.Exercise220.mem_predSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:02:06.900405+00:00
-- url     : https://prove2.me/theorems/767e45ac-b822-5214-9471-2e3474d332f9
-- title:
--   Exercise220: mem pred Set
-- statement:
--   The Exercise220 construction uses the mem pred Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise220.lean#L153-L153
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise220.lean#L153-L153

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Mathlib.Data.Set.Finite.Basic
import Definitions.hex_d1.hex_56.Def_Scott1980_Neighborhood_Exercise220
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise220
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise220.mem_predSet {S : Set ℕ} {n : ℕ} : n ∈ predSet S ↔ n + 1 ∈ S := by sorry
