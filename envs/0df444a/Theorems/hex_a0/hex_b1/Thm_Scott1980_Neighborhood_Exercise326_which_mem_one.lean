-- Prove2me | Theorems.hex_a0.hex_b1.Thm_Scott1980_Neighborhood_Exercise326_which_mem_one
-- name    : Scott1980.Neighborhood.Exercise326.which_mem_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:20:54.519069+00:00
-- url     : https://prove2.me/theorems/a0b1b732-6659-5b4f-815d-00ce79987718
-- title:
--   Exercise326: which mem one
-- statement:
--   `which(x)` selects `false` (`{1} ∈ which x`) exactly when `x` reaches into the right copy.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326Sum.lean#L234-L247
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326Sum.lean#L234-L247

import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise326
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem Scott1980.Neighborhood.Exercise326.which_mem_one {x : (sum V₀ V₁ h₀ h₁).Element} :
    ((whichMap V₀ V₁ h₀ h₁).toElementMap x).mem Example12.one
      ↔ ∃ Y, V₁.mem Y ∧ x.mem (inj₁ Y) := by sorry
