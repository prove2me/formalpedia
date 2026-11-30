-- Prove2me | Theorems.hex_ce.hex_24.Thm_Scott1980_Neighborhood_Subsystem_antisymm
-- name    : Scott1980.Neighborhood.Subsystem.antisymm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:20:08.328797+00:00
-- url     : https://prove2.me/theorems/ce24a9fa-377f-52f8-bf85-7b120a4aeb9b
-- title:
--   Subsystem: antisymm
-- statement:
--   The subsystem relation is **antisymmetric**: `D ◁ E` and `E ◁ D` force `D = E`. (Mutual `sub`
--   gives equal `mem`, and `master_eq` gives equal masters.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition610.lean#L90-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition610.lean#L90-L91

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
variable {α : Type*}
open Scott1980.Neighborhood.Subsystem

theorem Scott1980.Neighborhood.Subsystem.antisymm {D E : NeighborhoodSystem α} (h₁ : D ◁ E) (h₂ : E ◁ D) : D = E := by sorry
