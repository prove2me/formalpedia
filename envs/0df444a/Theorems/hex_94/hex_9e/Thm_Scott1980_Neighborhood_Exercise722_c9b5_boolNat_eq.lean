-- Prove2me | Theorems.hex_94.hex_9e.Thm_Scott1980_Neighborhood_Exercise722_c9b5_boolNat_eq
-- name    : Scott1980.Neighborhood.Exercise722.c9b5_boolNat_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:26:40.543014+00:00
-- url     : https://prove2.me/theorems/949ec085-34d1-5ad4-a510-ea35ec6954bc
-- title:
--   Exercise722: c9b5 bool Nat eq
-- statement:
--   The Exercise722 construction uses the c9b5 bool Nat eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L479-L480
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Presentation.lean#L479-L480

import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_0c.hex_5b.Def_Scott1980_Neighborhood_Exercise722Decide
import Definitions.hex_03.hex_fd.Def_Scott1980_Neighborhood_Exercise722Presentation
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open Set Domain.Recursive
set_option maxHeartbeats 5000000

theorem Scott1980.Neighborhood.Exercise722.c9b5_boolNat_eq (b : Bool) : Domain.Recursive.c9b5_boolNat b = boolNat b := by sorry
