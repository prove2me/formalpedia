-- Prove2me | Theorems.hex_c8.hex_59.Thm_Scott1980_Neighborhood_NeighborhoodSystem_consistent_iff_interUpTo_mem
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.consistent_iff_interUpTo_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:45:23.379056+00:00
-- url     : https://prove2.me/theorems/c8592972-a83d-5708-a9e3-3aeca0351561
-- title:
--   Neighborhood System: consistent iff inter Up To mem
-- statement:
--   **Theorem 1.1c (consistency characterization).** "Consequently, `X₀, …, Xₙ₋₁` is
--   consistent in `𝒟` iff `⋂_{i < n} Xᵢ ∈ 𝒟`." (Given `Xᵢ ∈ 𝒟` for all `i < n`.)
--
--   * `→` is the extension property `interUpTo_mem`;
--   * `←` is immediate: the intersection is its own common lower bound.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L214-L219
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L214-L219

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.consistent_iff_interUpTo_mem (X : ℕ → Set α) {n : ℕ}
    (hX : ∀ i, i < n → V.mem (X i)) :
    V.Consistent X n ↔ V.mem (V.interUpTo X n) := by sorry
