-- Prove2me | Theorems.hex_8b.hex_c9.Thm_Scott1980_Neighborhood_Exercise218_kMap_not_injective
-- name    : Scott1980.Neighborhood.Exercise218.kMap_not_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:19:33.088299+00:00
-- url     : https://prove2.me/theorems/8bc9e5c5-00cc-55c6-b0da-5b428ea7c842
-- title:
--   Exercise218: k Map not injective
-- statement:
--   **Exercise 2.18 — `k` is not one-one.** `↑(0Σ*)` and `↑(1Σ*)` are distinct finite elements that
--   `k` collapses to `⊥` (a length-1 prefix is an incomplete pair, so its bit is dropped).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise218.lean#L197-L204
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise218.lean#L197-L204

import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_0c.hex_f5.Def_Scott1980_Neighborhood_Exercise218
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise218
open Scott1980.Neighborhood NeighborhoodSystem ExampleB ApproximableMap

theorem Scott1980.Neighborhood.Exercise218.kMap_not_injective : ¬ Function.Injective kMap.toElementMap := by sorry
