-- Prove2me | Theorems.hex_62.hex_77.Thm_Scott1980_Neighborhood_Exercise724_bitToNat_injective
-- name    : Scott1980.Neighborhood.Exercise724.bitToNat_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:23:55.54458+00:00
-- url     : https://prove2.me/theorems/6277c5aa-82a0-5a8d-a3ed-644e7ceef7ae
-- title:
--   Exercise724: bit To Nat injective
-- statement:
--   The Exercise724 construction uses the bit To Nat injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L836-L837
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L836-L837

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive

theorem Scott1980.Neighborhood.Exercise724.bitToNat_injective : Function.Injective bitToNat := by sorry
