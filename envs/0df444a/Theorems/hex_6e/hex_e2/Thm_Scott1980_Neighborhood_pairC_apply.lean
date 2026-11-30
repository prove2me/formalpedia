-- Prove2me | Theorems.hex_6e.hex_e2.Thm_Scott1980_Neighborhood_pairC_apply
-- name    : Scott1980.Neighborhood.pairC_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:37:01.654438+00:00
-- url     : https://prove2.me/theorems/6ee2f405-f537-40c8-bdfe-25ec4b0858aa
-- title:
--   Neighborhood: pair C apply
-- statement:
--   The Neighborhood construction uses the pair C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L79-L81
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L79-L81

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.pairC_apply (x : V₀.Element) (y : V₁.Element) :
    (toApproxMap ((pairC V₀ V₁).toElementMap x)).toElementMap y = pair x y := by sorry
