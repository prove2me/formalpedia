-- Prove2me | Theorems.hex_9e.hex_f0.Thm_Scott1980_Neighborhood_NeighborhoodSystem_ext
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:56:47.715887+00:00
-- url     : https://prove2.me/theorems/9ef0a649-40e6-45a4-8b27-e04500e39102
-- title:
--   Neighborhood System: ext
-- statement:
--   Two neighbourhood systems with the same `mem` and the same `master` are equal (the remaining
--   fields of `NeighborhoodSystem` are `Prop`s).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition610.lean#L79-L86
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition610.lean#L79-L86

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
variable {α : Type*}
open Scott1980.Neighborhood.Subsystem

theorem Scott1980.Neighborhood.NeighborhoodSystem.ext {D E : NeighborhoodSystem α}
    (hmem : ∀ X, D.mem X ↔ E.mem X) (hmaster : D.master = E.master) : D = E := by sorry
