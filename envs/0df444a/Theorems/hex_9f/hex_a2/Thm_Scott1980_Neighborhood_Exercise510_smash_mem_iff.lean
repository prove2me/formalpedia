-- Prove2me | Theorems.hex_9f.hex_a2.Thm_Scott1980_Neighborhood_Exercise510_smash_mem_iff
-- name    : Scott1980.Neighborhood.Exercise510.smash_mem_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T11:12:48.478158+00:00
-- url     : https://prove2.me/theorems/9fa26e5b-5c35-56fe-969c-e4c20b79e85b
-- title:
--   Exercise510: smash mem iff
-- statement:
--   The Exercise510 construction uses the smash mem iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise510.lean#L133-L135
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise510.lean#L133-L135

import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_76.hex_4f.Def_Scott1980_Neighborhood_Exercise510
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise510
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β γ : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}

theorem Scott1980.Neighborhood.Exercise510.smash_mem_iff {W : Set (α ⊕ β)} :
    (smash V₀ V₁).mem W ↔
      W = prodNbhd V₀.master V₁.master ∨ SmashProper V₀ V₁ W := by sorry
