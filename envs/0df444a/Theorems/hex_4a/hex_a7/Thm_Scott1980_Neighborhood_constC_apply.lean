-- Prove2me | Theorems.hex_4a.hex_a7.Thm_Scott1980_Neighborhood_constC_apply
-- name    : Scott1980.Neighborhood.constC_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:06:24.531144+00:00
-- url     : https://prove2.me/theorems/4aa79b88-6967-51ff-bd95-cde43a8dd9a7
-- title:
--   Neighborhood: const C apply
-- statement:
--   The Neighborhood construction uses the const C apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L120-L122
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L120-L122

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.constC_apply (k : V₁.Element) (x : V₀.Element) :
    (toApproxMap ((constC V₀ V₁).toElementMap k)).toElementMap x = k := by sorry
