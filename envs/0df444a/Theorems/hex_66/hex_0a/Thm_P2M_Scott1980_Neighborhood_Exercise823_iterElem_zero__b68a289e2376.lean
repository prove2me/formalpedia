-- Prove2me | Theorems.hex_66.hex_0a.Thm_P2M_Scott1980_Neighborhood_Exercise823_iterElem_zero__b68a289e2376
-- name    : P2M_Scott1980_Neighborhood_Exercise823_iterElem_zero__b68a289e2376
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:07:13.491114+00:00
-- url     : https://prove2.me/theorems/660a3042-bc50-5fbb-99fb-0038da1442c1
-- title:
--   P2 M Scott1980 Neighborhood Exercise823 iter Elem zero  b68a289e2376: P2 M Scott1980 Neighborhood Exercise823 iter Elem zero  b68a289e2376
-- statement:
--   The P2 M Scott1980 Neighborhood Exercise823 iter Elem zero  b68a289e2376 construction uses the P2 M Scott1980 Neighborhood Exercise823 iter Elem zero  b68a289e2376 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L208-L211
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise823.lean#L208-L211

import Definitions.hex_30.hex_7d.Def_Scott1980_Neighborhood_Theorem86
import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_51.hex_9e.Def_Scott1980_Neighborhood_Exercise816
import Definitions.hex_64.hex_c5.Def_Scott1980_Neighborhood_Exercise823
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap Sub8_6
open Scott1980.Neighborhood.Exercise823
variable {α : Type} {E : NeighborhoodSystem α}

theorem P2M_Scott1980_Neighborhood_Exercise823_iterElem_zero__b68a289e2376 (t : ApproximableMap (funSpace E E) (funSpace E E)) :
    t.iterElem 0 = (funSpace E E).bot := by sorry

alias «Scott1980».«Neighborhood».«Exercise823».«iterElem_zero'» := P2M_Scott1980_Neighborhood_Exercise823_iterElem_zero__b68a289e2376
