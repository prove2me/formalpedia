-- Prove2me | Theorems.hex_93.hex_f6.Thm_Scott1980_Neighborhood_toFilter_le_iff
-- name    : Scott1980.Neighborhood.toFilter_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:08:36.142134+00:00
-- url     : https://prove2.me/theorems/93f6202a-5a16-5058-9a0b-8482eca37e97
-- title:
--   Neighborhood: to Filter le iff
-- statement:
--   The Neighborhood construction uses the to Filter le iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L452-L453
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/FunctionSpace.lean#L452-L453

import Definitions.hex_38.hex_8d.Def_Scott1980_Neighborhood_Product
import Definitions.hex_00.hex_03.Def_Scott1980_Neighborhood_Exercise127
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α β γ : Type*} {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.toFilter_le_iff {f g : ApproximableMap V₀ V₁} : toFilter f ≤ toFilter g ↔ f ≤ g := by sorry
