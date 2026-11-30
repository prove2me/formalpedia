-- Prove2me | Theorems.hex_bb.hex_4d.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_mem
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.PDmem_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:42:32.470542+00:00
-- url     : https://prove2.me/theorems/bb4d5342-376e-56dc-81ef-b0aeed0ae4a3
-- title:
--   Neighborhood System: PDmem mem
-- statement:
--   **Every member of a `ℙ𝒟`-neighbourhood is a `𝒟`-neighbourhood.**
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L93-L96
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise719.lean#L93-L96

import Definitions.hex_d8.hex_05.Def_Scott1980_Neighborhood_Proposition710
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_33.hex_ce.Def_Scott1980_Neighborhood_FunctionSpace
import Definitions.hex_8e.hex_2f.Def_Scott1980_Neighborhood_Exercise719
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α β γ : Type*}
open Scott1980.Neighborhood.NeighborhoodSystem
variable (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.PDmem_mem {A : Set (Set α)} (hA : V.PDmem A) {X : Set α} (hX : X ∈ A) : V.mem X := by sorry
