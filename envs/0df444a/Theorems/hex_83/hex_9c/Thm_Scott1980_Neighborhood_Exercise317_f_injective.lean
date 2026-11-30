-- Prove2me | Theorems.hex_83.hex_9c.Thm_Scott1980_Neighborhood_Exercise317_f_injective
-- name    : Scott1980.Neighborhood.Exercise317.f_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:30:52.672071+00:00
-- url     : https://prove2.me/theorems/839ccc53-9cc3-5428-b93e-cb3f83ad41fa
-- title:
--   Exercise317: f injective
-- statement:
--   **`f` is one-one.** Since `g ∘ f = I_B`, the elementwise map of `f` is injective.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise317.lean#L224-L228
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise317.lean#L224-L228

import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_70.hex_50.Def_Scott1980_Neighborhood_Exercise317
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise317
open Scott1980.Neighborhood NeighborhoodSystem ExampleB ApproximableMap

theorem Scott1980.Neighborhood.Exercise317.f_injective : Function.Injective f.toElementMap := by sorry
