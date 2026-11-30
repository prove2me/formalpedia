-- Prove2me | Theorems.hex_52.hex_08.Thm_Scott1980_Neighborhood_Exercise317_prefix_of_encSet_subset
-- name    : Scott1980.Neighborhood.Exercise317.prefix_of_encSet_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:42:31.613077+00:00
-- url     : https://prove2.me/theorems/52082337-d01b-5e43-bb9d-a8955123ae62
-- title:
--   Exercise317: prefix of enc Set subset
-- statement:
--   **Prefix recovery.** `encSet σ ⊆ encSet τ` forces `τ` to be an initial segment of `σ`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise317.lean#L137-L152
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise317.lean#L137-L152

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_70.hex_50.Def_Scott1980_Neighborhood_Exercise317
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise317
open Scott1980.Neighborhood NeighborhoodSystem ExampleB ApproximableMap

theorem Scott1980.Neighborhood.Exercise317.prefix_of_encSet_subset {σ τ : Str} (h : encSet σ ⊆ encSet τ) : τ <+: σ := by sorry
