-- Prove2me | Theorems.hex_81.hex_57.Thm_Scott1980_Neighborhood_Exercise516_neg_cons_true
-- name    : Scott1980.Neighborhood.Exercise516.neg_cons_true
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T17:41:22.231653+00:00
-- url     : https://prove2.me/theorems/8157dac6-dec9-5885-82af-cb958e00c54b
-- title:
--   Exercise516: neg cons true
-- statement:
--   **Exercise 5.16 — the recursion for `neg`, case `1`.** `neg(1·x) = 0·neg(x)` as a map identity.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L199-L208
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise516.lean#L199-L208

import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_7e.hex_00.Def_Scott1980_Neighborhood_Exercise516
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise516
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44 Exercise419
variable {β : Type*}

theorem Scott1980.Neighborhood.Exercise516.neg_cons_true : negMap.comp (consMap true) = (consMap false).comp negMap := by sorry
