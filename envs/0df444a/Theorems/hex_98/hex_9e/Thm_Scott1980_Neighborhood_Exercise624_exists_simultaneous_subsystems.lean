-- Prove2me | Theorems.hex_98.hex_9e.Thm_Scott1980_Neighborhood_Exercise624_exists_simultaneous_subsystems
-- name    : Scott1980.Neighborhood.Exercise624.exists_simultaneous_subsystems
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:31:40.973971+00:00
-- url     : https://prove2.me/theorems/989e84af-c7bb-5d23-9bc6-4b3d8b655bfb
-- title:
--   Exercise624: exists simultaneous subsystems
-- statement:
--   **Exercise 6.24 (object level).** By the double fixed-point method there exist `∅`-free systems
--   `D`, `E` over `{0,1}*` such that `{D} ◁ D + (D×E)` and `{E} ◁ D + E` **simultaneously**. These two
--   facts are exactly the joint hypothesis of the simultaneous Theorem 6.14, which then yields the
--   required isomorphisms `D ≅ D + (D×E)` and `E ≅ D + E`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L241-L243
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L241-L243

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624

theorem Scott1980.Neighborhood.Exercise624.exists_simultaneous_subsystems :
    ∃ D E : ScottSys, D.sys ◁ (D.sum (D.prod E)).sys ∧ E.sys ◁ (D.sum E).sys := by sorry
