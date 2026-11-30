-- Prove2me | Theorems.hex_57.hex_b3.Thm_Scott1980_Neighborhood_Exercise722_catEps_step_inr_none
-- name    : Scott1980.Neighborhood.Exercise722.catEps_step_inr_none
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T09:18:22.601124+00:00
-- url     : https://prove2.me/theorems/57b3fa74-3cc6-547f-a181-f25117412c31
-- title:
--   Exercise722: cat Eps step inr none
-- statement:
--   The Exercise722 construction uses the cat Eps step inr none property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Cat.lean#L61-L62
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise722Cat.lean#L61-L62

import Definitions.hex_70.hex_0a.Def_Scott1980_Neighborhood_Exercise722Regular
import Mathlib.Computability.EpsilonNFA
import Definitions.hex_97.hex_77.Def_Scott1980_Neighborhood_Exercise722Cat
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.Exercise722
open scoped Computability
open Sum Set
variable {σ₁ σ₂ : Type}
variable (M₁ : NFA Bool σ₁) (M₂ : NFA Bool σ₂)

theorem Scott1980.Neighborhood.Exercise722.catEps_step_inr_none (s : σ₂) :
    (catEps M₁ M₂).step (inr s) none = ∅ := by sorry

attribute [defeq] Scott1980.Neighborhood.Exercise722.catEps_step_inr_none
