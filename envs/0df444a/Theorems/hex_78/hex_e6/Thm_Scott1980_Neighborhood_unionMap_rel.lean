-- Prove2me | Theorems.hex_78.hex_e6.Thm_Scott1980_Neighborhood_unionMap_rel
-- name    : Scott1980.Neighborhood.unionMap_rel
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:43:58.13814+00:00
-- url     : https://prove2.me/theorems/78e6301b-f62d-54c8-968f-cd870a1db90f
-- title:
--   Neighborhood: union Map rel
-- statement:
--   The Neighborhood construction uses the union Map rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise720.lean#L116-L118
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise720.lean#L116-L118

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
import Definitions.hex_f9.hex_cf.Def_Scott1980_Neighborhood_Exercise720
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*}

theorem Scott1980.Neighborhood.unionMap_rel {V : NeighborhoodSystem α} {A : Set (Set (Set α))} {B : Set (Set α)} :
    (unionMap V).rel A B ↔ V.PowerDomain.PDmem A ∧ V.PDmem B ∧ ∀ S ∈ A, ∀ X ∈ S, ∃ Y ∈ B, X ⊆ Y := by sorry
