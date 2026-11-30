-- Prove2me | Theorems.hex_b0.hex_1e.Thm_Scott1980_Neighborhood_Exercise516_neg_cons_false
-- name    : Scott1980.Neighborhood.Exercise516.neg_cons_false
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:41:21.486593+00:00
-- url     : https://prove2.me/theorems/b01ed050-211b-54e9-9ae5-b16c54cda662
-- title:
--   Exercise516: neg cons false
-- statement:
--   **Exercise 5.16 — the recursion for `neg`, case `0`.** `neg(0·x) = 1·neg(x)` as a map identity.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L187-L196
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L187-L196

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise516.neg_cons_false : negMap.comp (consMap false) = (consMap true).comp negMap := by sorry
