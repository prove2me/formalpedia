-- Prove2me | Theorems.hex_96.hex_e6.Thm_Scott1980_Neighborhood_subset_of_fiber_subset
-- name    : Scott1980.Neighborhood.subset_of_fiber_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:25:45.682554+00:00
-- url     : https://prove2.me/theorems/96e643f5-7f23-5ffb-a1ca-471905eec87b
-- title:
--   Neighborhood: subset of fiber subset
-- statement:
--   The Neighborhood construction uses the subset of fiber subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise316.lean#L66-L67
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise316.lean#L66-L67

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}

theorem Scott1980.Neighborhood.subset_of_fiber_subset {W W' : Set (ℕ × α)} (h : ∀ i, fiber W i ⊆ fiber W' i) :
    W ⊆ W' := by sorry
