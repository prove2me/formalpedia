-- Prove2me | Theorems.hex_ba.hex_d3.Thm_Scott1980_Neighborhood_NeighborhoodSystem_le_iUnion
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.le_iUnion
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:08:18.829032+00:00
-- url     : https://prove2.me/theorems/bad35eff-623b-5a9f-8a03-37d847574c38
-- title:
--   Neighborhood System: le i Union
-- statement:
--   `xₙ ⊑ ⋃ₙ xₙ`: every member of the sequence approximates the union.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem111.lean#L83-L85
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem111.lean#L83-L85

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Monotone.Basic
import Definitions.hex_79.hex_e7.Def_Scott1980_Neighborhood_Theorem111
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.le_iUnion (x : ℕ → V.Element) (hmono : Monotone x) (n : ℕ) :
    x n ≤ V.iUnion x hmono := by sorry
