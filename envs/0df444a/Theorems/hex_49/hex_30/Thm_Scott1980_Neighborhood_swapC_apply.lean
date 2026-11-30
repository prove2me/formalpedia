-- Prove2me | Theorems.hex_49.hex_30.Thm_Scott1980_Neighborhood_swapC_apply
-- name    : Scott1980.Neighborhood.swapC_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:49:19.242911+00:00
-- url     : https://prove2.me/theorems/49309b88-312c-557f-b803-65b84a9ebaac
-- title:
--   Neighborhood: swap C apply
-- statement:
--   The Neighborhood construction uses the swap C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L98-L100
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L98-L100

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.swapC_apply (x : V₀.Element) (y : V₁.Element) :
    (swapC V₀ V₁).toElementMap (pair x y) = pair y x := by sorry
