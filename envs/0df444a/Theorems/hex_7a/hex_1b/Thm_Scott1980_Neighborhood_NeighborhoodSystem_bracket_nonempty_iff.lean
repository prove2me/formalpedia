-- Prove2me | Theorems.hex_7a.hex_1b.Thm_Scott1980_Neighborhood_NeighborhoodSystem_bracket_nonempty_iff
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.bracket_nonempty_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:16:14.58638+00:00
-- url     : https://prove2.me/theorems/7a1b4e8d-a931-5ec5-a84e-b258ecea7b34
-- title:
--   Neighborhood System: bracket nonempty iff
-- statement:
--   `[X] ≠ ∅ ⟺ X ∈ 𝒟`. `→` reads `X ∈ 𝒟` off any element of `[X]`; `←` exhibits `↑X`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise121.lean#L94-L97
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise121.lean#L94-L97

import Definitions.hex_35.hex_fd.Def_Scott1980_Neighborhood_Theorem110
import Definitions.hex_23.hex_91.Def_Scott1980_Neighborhood_Exercise121
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.bracket_nonempty_iff {X : Set α} : (V.bracket X).Nonempty ↔ V.mem X := by sorry
