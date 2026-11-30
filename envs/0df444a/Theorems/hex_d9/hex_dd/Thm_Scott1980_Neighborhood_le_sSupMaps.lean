-- Prove2me | Theorems.hex_d9.hex_dd.Thm_Scott1980_Neighborhood_le_sSupMaps
-- name    : Scott1980.Neighborhood.le_sSupMaps
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:36:15.376509+00:00
-- url     : https://prove2.me/theorems/d9ddad1b-7377-5e2c-8e71-c1a16cdd0f10
-- title:
--   Neighborhood: le s Sup Maps
-- statement:
--   The Neighborhood construction uses the le s Sup Maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L506-L511
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L506-L511

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.le_sSupMaps {F : Set (ApproximableMap V₀ V₁)} (hF : PointwiseBounded F)
    {f : ApproximableMap V₀ V₁} (hf : f ∈ F) : f ≤ sSupMaps F hF := by sorry
