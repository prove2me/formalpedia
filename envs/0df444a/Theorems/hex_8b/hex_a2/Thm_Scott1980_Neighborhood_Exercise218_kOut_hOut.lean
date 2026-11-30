-- Prove2me | Theorems.hex_8b.hex_a2.Thm_Scott1980_Neighborhood_Exercise218_kOut_hOut
-- name    : Scott1980.Neighborhood.Exercise218.kOut_hOut
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:27:14.1382+00:00
-- url     : https://prove2.me/theorems/8ba2dd1f-0c7a-52dc-8e2a-c11944524b39
-- title:
--   Exercise218: k Out h Out
-- statement:
--   **`k` inverts `h` on prefixes.** `kOut (hOut σ) = σ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise218.lean#L79-L82
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise218.lean#L79-L82

import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_0c.hex_f5.Def_Scott1980_Neighborhood_Exercise218
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise218
open Scott1980.Neighborhood NeighborhoodSystem ExampleB ApproximableMap

theorem Scott1980.Neighborhood.Exercise218.kOut_hOut (σ : Str) : kOut (hOut σ) = σ := by sorry
