-- Prove2me | Theorems.hex_7e.hex_ca.Thm_Scott1980_Neighborhood_Exercise724_T_isEffectivelyGiven
-- name    : Scott1980.Neighborhood.Exercise724.T_isEffectivelyGiven
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:36:09.333565+00:00
-- url     : https://prove2.me/theorems/7ecad899-d708-53d3-956d-ae9e519af080
-- title:
--   Exercise724: T is Effectively Given
-- statement:
--   The Exercise724 construction uses the T is Effectively Given property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1106-L1106
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L1106-L1106

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive
open Scott1980.Neighborhood.Example12 (Token zero one)

theorem Scott1980.Neighborhood.Exercise724.T_isEffectivelyGiven : Example23.T.IsEffectivelyGiven := by sorry
