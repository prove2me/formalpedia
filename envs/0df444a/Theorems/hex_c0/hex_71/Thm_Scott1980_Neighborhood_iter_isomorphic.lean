-- Prove2me | Theorems.hex_c0.hex_71.Thm_Scott1980_Neighborhood_iter_isomorphic
-- name    : Scott1980.Neighborhood.iter_isomorphic
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T15:25:38.214573+00:00
-- url     : https://prove2.me/theorems/c0710eaf-b9b3-57fc-a208-4d8d87a46952
-- title:
--   Neighborhood: iter isomorphic
-- statement:
--   **Exercise 3.16 (Scott 1981, PRG-19).** `𝒟^∞ ≅ 𝒟 × 𝒟^∞`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise316.lean#L302-L303
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise316.lean#L302-L303

import Definitions.hex_30.hex_44.Def_Scott1980_Neighborhood_Exercise315
import Definitions.hex_9c.hex_19.Def_Scott1980_Neighborhood_Exercise316
import Theorems.hex_40.hex_3d.Thm_Scott1980_Neighborhood_Isomorphic_prod

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (V : NeighborhoodSystem α)
variable {V}

theorem Scott1980.Neighborhood.iter_isomorphic (V : NeighborhoodSystem α) : iterSys V ≅ᴰ prod V (iterSys V) := by sorry
