-- Prove2me | Theorems.hex_9f.hex_3c.Thm_Scott1980_Neighborhood_Exercise824_iterElem_succ_pair
-- name    : Scott1980.Neighborhood.Exercise824.iterElem_succ_pair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:02:57.098836+00:00
-- url     : https://prove2.me/theorems/9f3c980c-f8b1-5f4a-9a3e-acda38f65e34
-- title:
--   Exercise824: iter Elem succ pair
-- statement:
--   The Exercise824 construction uses the iter Elem succ pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L178-L182
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise824.lean#L178-L182

import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
import Definitions.hex_94.hex_3a.Def_Scott1980_Neighborhood_Exercise824
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6 Exercise823
open Scott1980.Neighborhood.Exercise824
variable {α : Type} {E : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.Exercise824.iterElem_succ_pair (s t : ApproximableMap (PairSpace (E := E)) (funSpace E E)) (n : ℕ) :
    (paired s t).iterElem (n + 1) = (paired s t).toElementMap ((paired s t).iterElem n) := by sorry
