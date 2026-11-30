-- Prove2me | Theorems.hex_8d.hex_3f.Thm_Scott1980_Neighborhood_toElementMap_sSupMaps
-- name    : Scott1980.Neighborhood.toElementMap_sSupMaps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:36:40.032629+00:00
-- url     : https://prove2.me/theorems/8d3f865b-54c4-5fe1-aebf-c79d05a11687
-- title:
--   Neighborhood: to Element Map s Sup Maps
-- statement:
--   The Neighborhood construction uses the to Element Map s Sup Maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L523-L544
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L523-L544

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.toElementMap_sSupMaps {F : Set (ApproximableMap V₀ V₁)} (hF : PointwiseBounded F)
    (x : V₀.Element) :
    (sSupMaps F hF).toElementMap x =
      V₁.sSup (Set.image (fun f => f.toElementMap x) F) (hF x) := by sorry
