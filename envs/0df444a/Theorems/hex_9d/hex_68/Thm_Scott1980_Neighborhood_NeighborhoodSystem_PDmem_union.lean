-- Prove2me | Theorems.hex_9d.hex_68.Thm_Scott1980_Neighborhood_NeighborhoodSystem_PDmem_union
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.PDmem_union
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:22.093136+00:00
-- url     : https://prove2.me/theorems/9d687ab3-c7e7-4c4a-8a2d-14e95e9fa114
-- title:
--   Neighborhood System: PDmem union
-- statement:
--   **Definition 7.9 — closure under finite unions.** `ℙ𝒟` is closed under binary union
--   (concatenate the index lists); with `PDmem_empty` this gives closure under all finite unions,
--   which is exactly how Scott defines the family.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition79.lean#L112-L129
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition79.lean#L112-L129

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_12.hex_e6.Def_Scott1980_Neighborhood_Exercise120
import Mathlib.Tactic
import Definitions.hex_b1.hex_7a.Def_Scott1980_Neighborhood_Definition79
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.PDmem_union {W₁ W₂ : Set (Set α)} (h₁ : V.PDmem W₁) (h₂ : V.PDmem W₂) :
    V.PDmem (W₁ ∪ W₂) := by sorry
