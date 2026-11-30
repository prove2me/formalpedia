-- Prove2me | Theorems.hex_84.hex_65.Thm_Scott1980_Neighborhood_sSupMaps_le
-- name    : Scott1980.Neighborhood.sSupMaps_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T14:49:05.195704+00:00
-- url     : https://prove2.me/theorems/8465d573-d1c1-571f-b1d0-9b8fd1eb0a38
-- title:
--   Neighborhood: s Sup Maps le
-- statement:
--   The Neighborhood construction uses the s Sup Maps le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L513-L521
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L513-L521

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.sSupMaps_le {F : Set (ApproximableMap V₀ V₁)} (hF : PointwiseBounded F)
    {h : ApproximableMap V₀ V₁} (hh : ∀ f ∈ F, f ≤ h) : sSupMaps F hF ≤ h := by sorry
