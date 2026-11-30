-- Prove2me | Theorems.hex_a3.hex_f0.Thm_Scott1980_Neighborhood_ApproximableMap_secFixX_apply
-- name    : Scott1980.Neighborhood.ApproximableMap.secFixX_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:02:27.556581+00:00
-- url     : https://prove2.me/theorems/a3f0a9bb-d420-5fb8-ab02-0919f18ab92f
-- title:
--   Approximable Map: sec Fix X apply
-- statement:
--   The Approximable Map construction uses the sec Fix X apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition53.lean#L57-L59
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Proposition53.lean#L57-L59

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_0e.hex_ef.Def_Scott1980_Neighborhood_Proposition53
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
open Scott1980.Neighborhood.ApproximableMap

theorem Scott1980.Neighborhood.ApproximableMap.secFixX_apply (τ : ApproximableMap (prod V₀ V₁) V₀) (y : V₁.Element) :
    (secFixX τ).toElementMap y = (sectionX τ y).fixElement := by sorry
