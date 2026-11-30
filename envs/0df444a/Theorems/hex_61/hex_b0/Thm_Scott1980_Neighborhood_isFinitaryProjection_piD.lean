-- Prove2me | Theorems.hex_61.hex_b0.Thm_Scott1980_Neighborhood_isFinitaryProjection_piD
-- name    : Scott1980.Neighborhood.isFinitaryProjection_piD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:45.125128+00:00
-- url     : https://prove2.me/theorems/61b03682-41ea-517f-9194-83cf37e1a350
-- title:
--   Neighborhood: is Finitary Projection pi D
-- statement:
--   **Exercise 8.27(b)(4): `piD d` is a finitary projection, for every `d`** (Exercise 8.27(b)(1)
--   specialized to `hii_piD`). Combined with Exercise 8.27(b)(0) (`isFinitary_piU_of_isFinitary_piD`),
--   this closes "`Π(d)` is a type" — Scott's own hint, in full, and *without even needing `d` to be a
--   polymorphic type* (a strictly stronger statement than the exercise asks for).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L823-L824
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L823-L824

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.isFinitaryProjection_piD (d : ApproximableMap U U) : IsFinitaryProjection (piD d) := by sorry
