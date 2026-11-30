-- Prove2me | Theorems.hex_a0.hex_92.Thm_Scott1980_Neighborhood_Exercise112_ns_mem
-- name    : Scott1980.Neighborhood.Exercise112.ns_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:08:31.591894+00:00
-- url     : https://prove2.me/theorems/a0923b05-8f82-5171-bbb3-fd3ae67057b5
-- title:
--   Exercise112: ns mem
-- statement:
--   The Exercise112 construction uses the ns mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise112.lean#L71-L71
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise112.lean#L71-L71

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_c6.hex_fa.Def_Scott1980_Neighborhood_Exercise112
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise112
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise112.ns_mem {X : Set ℕ} : neighborhoodSystem.mem X ↔ ∃ n, X = tail n := by sorry
