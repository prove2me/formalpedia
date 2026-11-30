-- Prove2me | Theorems.hex_d1.hex_fe.Thm_Scott1980_Neighborhood_Exercise419_one_def_strElem
-- name    : Scott1980.Neighborhood.Exercise419.one_def_strElem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:28:24.816897+00:00
-- url     : https://prove2.me/theorems/d1fef377-7fcc-5d04-9b76-f81b6289f996
-- title:
--   Exercise419: one def str Elem
-- statement:
--   **Exercise 4.19 (Scott 1981, PRG-19).** `one` is definable from `empty`, `zero`, `cond`: the
--   equation `one(x) = cond(empty(x), false, cond(zero(x), false, true))` holds on every total element
--   `σ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L288-L302
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise419.lean#L288-L302

import Definitions.hex_75.hex_80.Def_Scott1980_Neighborhood_Example44
import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_31.hex_25.Def_Scott1980_Neighborhood_Exercise419
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise419
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap ExampleB Example44
variable {β : Type*}
local notation "𝕥" => Example23.trueElt
local notation "𝕗" => Example23.falseElt

theorem Scott1980.Neighborhood.Exercise419.one_def_strElem (σ : Str) : oneMap.toElementMap (strElem σ) = oneDef (strElem σ) := by sorry
