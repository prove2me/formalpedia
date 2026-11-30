-- Prove2me | Theorems.hex_d4.hex_21.Thm_Scott1980_Neighborhood_Exercise218_hMap_not_surjective
-- name    : Scott1980.Neighborhood.Exercise218.hMap_not_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:19:54.991495+00:00
-- url     : https://prove2.me/theorems/d4213255-748e-5ed0-a497-d716df6c84d3
-- title:
--   Exercise218: h Map not surjective
-- statement:
--   **Exercise 2.18 — `h` is not an isomorphism.** It is not surjective: `↑(01Σ*)` is not in the
--   range (any preimage `x` satisfies `x = k(h(x))`, forcing `h(x) = ↑(00Σ*) ≠ ↑(01Σ*)`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise218.lean#L208-L216
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise218.lean#L208-L216

import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_0c.hex_f5.Def_Scott1980_Neighborhood_Exercise218
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise218
open Scott1980.Neighborhood NeighborhoodSystem ExampleB ApproximableMap

theorem Scott1980.Neighborhood.Exercise218.hMap_not_surjective : ¬ Function.Surjective hMap.toElementMap := by sorry
