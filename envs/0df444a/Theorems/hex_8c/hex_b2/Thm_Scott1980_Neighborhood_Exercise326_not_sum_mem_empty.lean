-- Prove2me | Theorems.hex_8c.hex_b2.Thm_Scott1980_Neighborhood_Exercise326_not_sum_mem_empty
-- name    : Scott1980.Neighborhood.Exercise326.not_sum_mem_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:27:15.343939+00:00
-- url     : https://prove2.me/theorems/8cb296fd-2317-4ea2-b437-e6d7f8d50929
-- title:
--   Exercise326: not sum mem empty
-- statement:
--   `∅` is never a sum-neighbourhood (every neighbourhood is non-empty).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326Sum.lean#L209-L215
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise326Sum.lean#L209-L215

import Definitions.hex_be.hex_2e.Def_Scott1980_Neighborhood_Exercise326
import Definitions.hex_42.hex_a7.Def_Scott1980_Neighborhood_Exercise319Sum
import Definitions.hex_2c.hex_60.Def_Scott1980_Neighborhood_Exercise326Sum
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise326
open Scott1980.Neighborhood NeighborhoodSystem ApproximableMap
variable {α β : Type*}
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β}
variable {h₀ : ∀ X, V₀.mem X → X.Nonempty} {h₁ : ∀ Y, V₁.mem Y → Y.Nonempty}

theorem Scott1980.Neighborhood.Exercise326.not_sum_mem_empty : ¬ (sum V₀ V₁ h₀ h₁).mem ∅ := by sorry
