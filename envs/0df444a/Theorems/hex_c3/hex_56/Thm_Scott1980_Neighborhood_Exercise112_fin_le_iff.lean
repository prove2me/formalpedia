-- Prove2me | Theorems.hex_c3.hex_56.Thm_Scott1980_Neighborhood_Exercise112_fin_le_iff
-- name    : Scott1980.Neighborhood.Exercise112.fin_le_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:08:45.403531+00:00
-- url     : https://prove2.me/theorems/c35699cf-a58b-5596-b30b-dea236203022
-- title:
--   Exercise112: fin le iff
-- statement:
--   The finite elements form an ascending chain: `fin n ⊑ fin m ↔ n ≤ m`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise112.lean#L81-L82
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise112.lean#L81-L82

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_c6.hex_fa.Def_Scott1980_Neighborhood_Exercise112
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise112
open Scott1980.Neighborhood NeighborhoodSystem

theorem Scott1980.Neighborhood.Exercise112.fin_le_iff (n m : ℕ) : fin n ≤ fin m ↔ n ≤ m := by sorry
