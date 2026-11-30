-- Prove2me | Theorems.hex_59.hex_4e.Thm_Scott1980_Neighborhood_toElementMap_sectionMap_principal
-- name    : Scott1980.Neighborhood.toElementMap_sectionMap_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:21:37.040994+00:00
-- url     : https://prove2.me/theorems/594e3dee-bad3-510b-a796-5cd75372ab05
-- title:
--   Neighborhood: to Element Map section Map principal
-- statement:
--   The Neighborhood construction uses the to Element Map section Map principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L250-L252
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L250-L252

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Theorems.hex_7c.hex_d8.Thm_Scott1980_Neighborhood_Isomorphic_symm

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {a : ApproximableMap E E}
variable {β : Type u} {F : NeighborhoodSystem β} (e : FixSet a ≃o F.Element)

theorem Scott1980.Neighborhood.toElementMap_sectionMap_principal {X : Set β} (hX : F.mem X) :
    (sectionMap e).toElementMap (F.principal hX) = (e.symm (F.principal hX)).1 := by sorry
