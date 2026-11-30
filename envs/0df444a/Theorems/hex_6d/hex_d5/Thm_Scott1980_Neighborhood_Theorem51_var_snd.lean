-- Prove2me | Theorems.hex_6d.hex_d5.Thm_Scott1980_Neighborhood_Theorem51_var_snd
-- name    : Scott1980.Neighborhood.Theorem51.var_snd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T16:43:50.508106+00:00
-- url     : https://prove2.me/theorems/6dd55dfc-a41f-5003-844b-645031dfd438
-- title:
--   Theorem51: var snd
-- statement:
--   The Theorem51 construction uses the var snd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem51.lean#L55-L56
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem51.lean#L55-L56

import Definitions.hex_f3.hex_d3.Def_Scott1980_Neighborhood_Table55
import Definitions.hex_87.hex_3e.Def_Scott1980_Neighborhood_Theorem51
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ δ : Type*}
  {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}
  {V₃ : NeighborhoodSystem δ}
open Scott1980.Neighborhood.Theorem51

theorem Scott1980.Neighborhood.Theorem51.var_snd (x : V₀.Element) (y : V₁.Element) :
    (proj₁ V₀ V₁).toElementMap (pair x y) = y := by sorry
