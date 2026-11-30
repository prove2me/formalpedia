-- Prove2me | Theorems.hex_b1.hex_7c.Thm_P2M_Scott1980_Neighborhood_P__apply_08427873dde2
-- name    : P2M_Scott1980_Neighborhood_P__apply_08427873dde2
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:56:09.619977+00:00
-- url     : https://prove2.me/theorems/b17c1f78-0a5a-5dd0-a944-9d42230a92ab
-- title:
--   P2 M Scott1980 Neighborhood P  apply 08427873dde2: P2 M Scott1980 Neighborhood P  apply 08427873dde2
-- statement:
--   The P2 M Scott1980 Neighborhood P  apply 08427873dde2 construction uses the P2 M Scott1980 Neighborhood P  apply 08427873dde2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L64-L66
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Table55.lean#L64-L66

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
  {V : NeighborhoodSystem α} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
  {V₂ : NeighborhoodSystem γ}

theorem P2M_Scott1980_Neighborhood_P__apply_08427873dde2 (x : V₀.Element) (y : V₁.Element) :
    (P₀ V₀ V₁).toElementMap (pair x y) = x := by sorry

alias «Scott1980».«Neighborhood».«P₀_apply» := P2M_Scott1980_Neighborhood_P__apply_08427873dde2
