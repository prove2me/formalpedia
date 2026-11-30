-- Prove2me | Theorems.hex_57.hex_c3.Thm_Scott1980_Neighborhood_NeighborhoodSystem_sInf_le
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.sInf_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:07:22.802841+00:00
-- url     : https://prove2.me/theorems/57c3958c-4427-5654-8797-6ba5ace8631e
-- title:
--   Neighborhood System: s Inf le
-- statement:
--   `sInf F ⊑ x` for every `x ∈ F`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L110-L112
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise118.lean#L110-L112

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic
import Definitions.hex_64.hex_f6.Def_Scott1980_Neighborhood_Exercise118
set_option autoImplicit true
set_option linter.unusedSimpArgs false
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.sInf_le (F : Set V.Element) (hF : F.Nonempty) {x : V.Element} (hx : x ∈ F) :
    V.sInf F hF ≤ x := by sorry
