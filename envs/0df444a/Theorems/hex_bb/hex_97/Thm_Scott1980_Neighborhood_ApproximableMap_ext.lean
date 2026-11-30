-- Prove2me | Theorems.hex_bb.hex_97.Thm_Scott1980_Neighborhood_ApproximableMap_ext
-- name    : Scott1980.Neighborhood.ApproximableMap.ext
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:29:08.124282+00:00
-- url     : https://prove2.me/theorems/bb970665-a565-434a-a542-16bcc4a996a0
-- title:
--   Approximable Map: ext
-- statement:
--   **Extensionality for the relation.** Two approximable maps with the same neighbourhood relation
--   are equal (the remaining fields are propositions).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L116-L120
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Approximable.lean#L116-L120

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Tactic.Set
import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α β γ δ : Type*}
open Scott1980.Neighborhood.ApproximableMap
variable {V₀ : NeighborhoodSystem α} {V₁ : NeighborhoodSystem β} {V₂ : NeighborhoodSystem γ}

theorem Scott1980.Neighborhood.ApproximableMap.ext {f g : ApproximableMap V₀ V₁} (h : ∀ X Y, f.rel X Y ↔ g.rel X Y) : f = g := by sorry
