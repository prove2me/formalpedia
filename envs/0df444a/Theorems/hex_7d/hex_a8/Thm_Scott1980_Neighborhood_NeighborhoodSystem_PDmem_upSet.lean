-- Prove2me | Theorems.hex_7d.hex_a8.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_upSet
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.PDmem_upSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:32.743394+00:00
-- url     : https://prove2.me/theorems/7da8399d-0874-5eb0-98e5-b14d6a8d87c9
-- title:
--   Neighborhood System: PDmem up Set
-- statement:
--   **Definition 7.9 — singletons.** Every down-set `↓X` (`X ∈ 𝒟`) is a neighbourhood of `ℙ𝒟`
--   (the case `n = 1`); these are exactly the neighbourhoods of the prepared system `𝒟†`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition79.lean#L96-L103
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition79.lean#L96-L103

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_12.hex_e6.Def_Scott1980_Neighborhood_Exercise120
import Mathlib.Tactic
import Definitions.hex_b1.hex_7a.Def_Scott1980_Neighborhood_Definition79
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.PDmem_upSet {X : Set α} (hX : V.mem X) : V.PDmem (V.upSet X) := by sorry
