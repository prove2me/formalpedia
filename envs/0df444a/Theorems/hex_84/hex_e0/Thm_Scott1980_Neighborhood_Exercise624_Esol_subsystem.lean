-- Prove2me | Theorems.hex_84.hex_e0.Thm_Scott1980_Neighborhood_Exercise624_Esol_subsystem
-- name    : Scott1980.Neighborhood.Exercise624.Esol_subsystem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:26:01.217143+00:00
-- url     : https://prove2.me/theorems/84e0da1c-0dcc-4bfa-a33e-85959292f986
-- title:
--   Exercise624: Esol subsystem
-- statement:
--   **`{Γ_E} ◁ D + E`.** The singleton system `E = {Γ_E}` is a subsystem of `D + E`: by the fixed
--   point its only neighbourhood `Γ_E` is the master of `D + E`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L226-L235
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise624.lean#L226-L235

import Definitions.hex_83.hex_a3.Def_Scott1980_Neighborhood_Exercise619PartB
import Definitions.hex_f6.hex_81.Def_Scott1980_Neighborhood_Exercise624
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Scott1980.Neighborhood.Exercise619
open Scott1980.Neighborhood.Example62 Scott1980.Neighborhood.ExampleB
open Scott1980.Neighborhood.Exercise624

theorem Scott1980.Neighborhood.Exercise624.Esol_subsystem : Esol.sys ◁ (Gsol Dsol Esol).sys := by sorry
