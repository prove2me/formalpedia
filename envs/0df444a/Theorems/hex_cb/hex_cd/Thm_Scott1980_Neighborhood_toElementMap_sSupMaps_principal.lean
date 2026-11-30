-- Prove2me | Theorems.hex_cb.hex_cd.Thm_Scott1980_Neighborhood_toElementMap_sSupMaps_principal
-- name    : Scott1980.Neighborhood.toElementMap_sSupMaps_principal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:36:12.242404+00:00
-- url     : https://prove2.me/theorems/cbcd971e-2369-5d1b-a835-662901b81250
-- title:
--   Neighborhood: to Element Map s Sup Maps principal
-- statement:
--   The Neighborhood construction uses the to Element Map s Sup Maps principal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L485-L488
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L485-L488

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.toElementMap_sSupMaps_principal {F : Set (ApproximableMap V₀ V₁)} (hF : PointwiseBounded F)
    {X : Set α} (hX : V₀.mem X) :
    (sSupMaps F hF).toElementMap (V₀.principal hX) = supOnPrincipal F hF X hX := by sorry
