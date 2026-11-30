-- Prove2me | Theorems.hex_bf.hex_35.Thm_Scott1980_Neighborhood_Exercise724_embStr_cons
-- name    : Scott1980.Neighborhood.Exercise724.embStr_cons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:24:05.842993+00:00
-- url     : https://prove2.me/theorems/bf3530b0-1290-51d8-9566-71e25b17007f
-- title:
--   Exercise724: emb Str cons
-- statement:
--   The Exercise724 construction uses the emb Str cons property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L844-L844
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise724.lean#L844-L844

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_33.hex_a7.Def_Scott1980_Neighborhood_Theorem75
import Definitions.hex_17.hex_06.Def_Scott1980_Neighborhood_Exercise724
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise724
open NeighborhoodSystem Domain.Recursive

theorem Scott1980.Neighborhood.Exercise724.embStr_cons (b : Bool) (s : ExampleB.Str) : embStr (b :: s) = bitToNat b :: embStr s := by sorry
