-- Prove2me | Theorems.hex_5b.hex_d0.Thm_Scott1980_Neighborhood_Exercise326_which_mem_zero
-- name    : Scott1980.Neighborhood.Exercise326.which_mem_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:20:32.497003+00:00
-- url     : https://prove2.me/theorems/5bd0d521-9661-5b5e-b4b1-3d2b75fc94d8
-- title:
--   Exercise326: which mem zero
-- statement:
--   `which(x)` selects `true` (`{0} ∈ which x`) exactly when `x` reaches into the left copy.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326Sum.lean#L218-L231
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326Sum.lean#L218-L231

import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise326
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem Scott1980.Neighborhood.Exercise326.which_mem_zero {x : (sum V₀ V₁ h₀ h₁).Element} :
    ((whichMap V₀ V₁ h₀ h₁).toElementMap x).mem Example12.zero
      ↔ ∃ X, V₀.mem X ∧ x.mem (inj₀ X) := by sorry
