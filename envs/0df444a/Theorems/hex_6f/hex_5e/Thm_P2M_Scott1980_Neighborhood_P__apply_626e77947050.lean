-- Prove2me | Theorems.hex_6f.hex_5e.Thm_P2M_Scott1980_Neighborhood_P__apply_626e77947050
-- name    : P2M_Scott1980_Neighborhood_P__apply_626e77947050
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:57:27.036073+00:00
-- url     : https://prove2.me/theorems/6f5ed91a-2189-5647-ac37-4dc88481d8bc
-- title:
--   P2 M Scott1980 Neighborhood P  apply 626e77947050: P2 M Scott1980 Neighborhood P  apply 626e77947050
-- statement:
--   The P2 M Scott1980 Neighborhood P  apply 626e77947050 construction uses the P2 M Scott1980 Neighborhood P  apply 626e77947050 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L68-L70
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L68-L70

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem P2M_Scott1980_Neighborhood_P__apply_626e77947050 (x : V₀.Element) (y : V₁.Element) :
    (P₁ V₀ V₁).toElementMap (pair x y) = y := by sorry

alias «Scott1980».«Neighborhood».«P₁_apply» := P2M_Scott1980_Neighborhood_P__apply_626e77947050
