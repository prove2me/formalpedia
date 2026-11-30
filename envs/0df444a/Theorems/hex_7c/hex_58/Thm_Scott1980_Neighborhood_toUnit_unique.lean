-- Prove2me | Theorems.hex_7c.hex_58.Thm_Scott1980_Neighborhood_toUnit_unique
-- name    : Scott1980.Neighborhood.toUnit_unique
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:17:20.900133+00:00
-- url     : https://prove2.me/theorems/7c585ac9-e38f-4768-b158-e3f2d64468ea
-- title:
--   Neighborhood: to Unit unique
-- statement:
--   The Neighborhood construction uses the to Unit unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise323.lean#L55-L55
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise323.lean#L55-L55

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_3b.hex_c1.Def_Scott1980_Neighborhood_Exercise323
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} (V : NeighborhoodSystem α)
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.toUnit_unique (f : ApproximableMap V unitSys) : f = toUnit V := by sorry
