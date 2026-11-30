-- Prove2me | Theorems.hex_98.hex_fc.Thm_Scott1980_Neighborhood_mapsBounded_to_filters
-- name    : Scott1980.Neighborhood.mapsBounded_to_filters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:47:45.624359+00:00
-- url     : https://prove2.me/theorems/98fc8bf7-2e30-45e3-b9dd-adb024c65124
-- title:
--   Neighborhood: maps Bounded to filters
-- statement:
--   The Neighborhood construction uses the maps Bounded to filters property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L473-L478
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L473-L478

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.mapsBounded_to_filters {F : Set (ApproximableMap V₀ V₁)} (h : MapsBounded F) :
    (funSpace V₀ V₁).Bounded (Set.image toFilter F) := by sorry
