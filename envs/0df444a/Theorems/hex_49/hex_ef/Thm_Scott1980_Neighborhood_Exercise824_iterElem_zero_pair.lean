-- Prove2me | Theorems.hex_49.hex_ef.Thm_Scott1980_Neighborhood_Exercise824_iterElem_zero_pair
-- name    : Scott1980.Neighborhood.Exercise824.iterElem_zero_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:02:57.156879+00:00
-- url     : https://prove2.me/theorems/49ef3aea-142e-5ac5-8a07-8bf9c29f4cb7
-- title:
--   Exercise824: iter Elem zero pair
-- statement:
--   The Exercise824 construction uses the iter Elem zero pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L184-L188
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L184-L188

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.iterElem_zero_pair (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) :
    (paired s t).iterElem 0 = (PairSpace (E := E)).bot := by sorry
