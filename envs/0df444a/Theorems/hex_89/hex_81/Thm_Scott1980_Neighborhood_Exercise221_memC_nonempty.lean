-- Prove2me | Theorems.hex_89.hex_81.Thm_Scott1980_Neighborhood_Exercise221_memC_nonempty
-- name    : Scott1980.Neighborhood.Exercise221.memC_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:30:46.012145+00:00
-- url     : https://prove2.me/theorems/898161e6-eebd-5d2c-ac6c-e4d3126adff4
-- title:
--   Exercise221: mem C nonempty
-- statement:
--   Every neighbourhood of `𝒞` is nonempty (there is no empty token).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise221.lean#L143-L146
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise221.lean#L143-L146

import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_c6.hex_c6.Def_Scott1980_Neighborhood_Exercise221
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise221
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise221.memC_nonempty {W : Set Str} (hW : C.mem W) : W.Nonempty := by sorry
