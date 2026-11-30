-- Prove2me | Theorems.hex_89.hex_50.Thm_P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
-- name    : P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:34:48.019725+00:00
-- url     : https://prove2.me/theorems/895073c7-c47d-469e-b264-32527963f0fa
-- title:
--   P2 M Scott1980 Neighborhood Approximable Map  mem to Element Map  b047a4182865: P2 M Scott1980 Neighborhood Approximable Map  mem to Element Map  b047a4182865
-- statement:
--   The P2 M Scott1980 Neighborhood Approximable Map  mem to Element Map  b047a4182865 construction uses the P2 M Scott1980 Neighborhood Approximable Map  mem to Element Map  b047a4182865 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L276-L277
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/ApproximableExercises.lean#L276-L277

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Mathlib.Data.Set.Image
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ : Type*}
open Scott1980.Neighborhood.ApproximableMap₂
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865 (f : ApproximableMap₂ V₀ V₁ V₂) (x : V₀.Element) (y : V₁.Element)
    {Z : Set γ} : (f.toElementMap₂ x y).mem Z ↔ ∃ X Y, x.mem X ∧ y.mem Y ∧ f.rel X Y Z := by sorry

alias «Scott1980».«Neighborhood».«ApproximableMap₂».«mem_toElementMap₂» := P2M_Scott1980_Neighborhood_ApproximableMap__mem_toElementMap__b047a4182865
