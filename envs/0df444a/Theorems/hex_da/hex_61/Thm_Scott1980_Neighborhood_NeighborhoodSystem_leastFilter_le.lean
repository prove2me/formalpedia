-- Prove2me | Theorems.hex_da.hex_61.Thm_Scott1980_Neighborhood_NeighborhoodSystem_leastFilter_le
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.leastFilter_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:17:55.08223+00:00
-- url     : https://prove2.me/theorems/da61baa5-0049-54a7-b7a4-5814ee46c56b
-- title:
--   Neighborhood System: least Filter le
-- statement:
--   **Exercise 1.18 — `leastFilter` is least.** Any filter `z` with `C ⊆ z` contains
--   `leastFilter C`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L156-L160
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L156-L160

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.leastFilter_le (C : Set (Set α)) (hCsub : ∀ X ∈ C, V.mem X)
    (hC : V.FinitelyConsistent C) (z : V.Element) (hz : ∀ W ∈ C, z.mem W) :
    V.leastFilter C hCsub hC ≤ z := by sorry
