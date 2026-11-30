-- Prove2me | Theorems.hex_c6.hex_59.Thm_Scott1980_Neighborhood_Exercise326_sum_element_trichotomy
-- name    : Scott1980.Neighborhood.Exercise326.sum_element_trichotomy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:25:13.210429+00:00
-- url     : https://prove2.me/theorems/c6597159-d9e7-54ca-ab2a-bc63b2031f0f
-- title:
--   Exercise326: sum element trichotomy
-- statement:
--   Trichotomy for a sum-element: it reaches the left copy, or the right copy, or is `⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326Sum.lean#L313-L325
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326Sum.lean#L313-L325

import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise326
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem Scott1980.Neighborhood.Exercise326.sum_element_trichotomy (x : (sum V₀ V₁ h₀ h₁).Element) :
    (∃ X, V₀.mem X ∧ x.mem (inj₀ X)) ∨ (∃ Y, V₁.mem Y ∧ x.mem (inj₁ Y)) ∨
      (∀ W, x.mem W → W = (sum V₀ V₁ h₀ h₁).master) := by sorry
