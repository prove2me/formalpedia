-- Prove2me | Theorems.hex_d9.hex_37.Thm_Scott1980_Neighborhood_Exercise419_condT_bot
-- name    : Scott1980.Neighborhood.Exercise419.condT_bot
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:04:33.0463+00:00
-- url     : https://prove2.me/theorems/d9370cf4-81c3-4005-9514-c15242ab5f90
-- title:
--   Exercise419: cond T bot
-- statement:
--   `cond(⊥, x, y) = ⊥` in `T`, phrased with `T.bot` (which the head-test `empty(⊥)` produces)
--   rather than the syntactically distinct `Example23.botElt` of `Exercise326.cond_bot`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L263-L275
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L263-L275

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}
local notation "𝕥" => Example23.trueElt
local notation "𝕗" => Example23.falseElt

theorem Scott1980.Neighborhood.Exercise419.condT_bot (x y : T.Element) :
    (Exercise326.cond T).toElementMap (pair T.bot (pair x y)) = T.bot := by sorry
