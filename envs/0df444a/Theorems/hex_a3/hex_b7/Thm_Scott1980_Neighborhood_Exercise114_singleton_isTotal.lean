-- Prove2me | Theorems.hex_a3.hex_b7.Thm_Scott1980_Neighborhood_Exercise114_singleton_isTotal
-- name    : Scott1980.Neighborhood.Exercise114.singleton_isTotal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:44:05.766129+00:00
-- url     : https://prove2.me/theorems/a3b7398d-f559-5450-a697-6a7e13231b2a
-- title:
--   Exercise114: singleton is Total
-- statement:
--   **Exercise 1.14 (total elements).** The principal filter of a *singleton* `{n}` is a total
--   (maximal) element: any `y` it approximates approximates it back. (A `y ⊋ ↑{n}` would contain some
--   `W ∌ n`; then `{n} ∩ W = ∅ ∈ y ⊆ 𝒟`, impossible.) These are exactly the total elements.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise114.lean#L82-L96
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise114.lean#L82-L96

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic
import Definitions.hex_8b.hex_09.Def_Scott1980_Neighborhood_Exercise114
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise114
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise114.singleton_isTotal (n : ℕ) :
    neighborhoodSystem.IsTotal (neighborhoodSystem.principal (mem_singleton n)) := by sorry
