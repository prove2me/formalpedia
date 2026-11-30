-- Prove2me | Theorems.hex_5d.hex_d1.Thm_Scott1980_Neighborhood_Exercise724_Lenum_subset_recDecidable
-- name    : Scott1980.Neighborhood.Exercise724.Lenum_subset_recDecidable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:35:45.686725+00:00
-- url     : https://prove2.me/theorems/5dd1c9f7-8f63-5800-af74-c9469ba856aa
-- title:
--   Exercise724: Lenum subset rec Decidable
-- statement:
--   `isPrefixChar` gives a `RecDecidable₂` decider for `Lenum n ⊆ Lenum m`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L385-L388
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L385-L388

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive

theorem Scott1980.Neighborhood.Exercise724.Lenum_subset_recDecidable : RecDecidable₂ (fun n m => Lenum n ⊆ Lenum m) := by sorry
