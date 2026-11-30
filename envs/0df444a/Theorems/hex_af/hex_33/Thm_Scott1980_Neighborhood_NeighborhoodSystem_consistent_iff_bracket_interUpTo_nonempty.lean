-- Prove2me | Theorems.hex_af.hex_33.Thm_Scott1980_Neighborhood_NeighborhoodSystem_consistent_iff_bracket_interUpTo_nonempty
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.consistent_iff_bracket_interUpTo_nonempty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:14:48.938211+00:00
-- url     : https://prove2.me/theorems/af336732-3f9d-5cfd-9b92-1cdbc37068bf
-- title:
--   Neighborhood System: consistent iff bracket inter Up To nonempty
-- statement:
--   **Exercise 1.21 — consistency via the intersection `[⋂]`.** For `X₀, …, Xₙ₋₁ ∈ 𝒟`,
--   `⟨Xᵢ⟩` is consistent iff `[⋂_{i<n} Xᵢ] ≠ ∅`. Combines Theorem 1.1c
--   (`consistent_iff_interUpTo_mem`) with `bracket_nonempty_iff`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise121.lean#L102-L106
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise121.lean#L102-L106

import Definitions.hex_35.hex_fd.Def_Scott1980_Neighborhood_Theorem110
import Definitions.hex_23.hex_91.Def_Scott1980_Neighborhood_Exercise121
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.consistent_iff_bracket_interUpTo_nonempty (X : ℕ → Set α) {n : ℕ}
    (hX : ∀ i, i < n → V.mem (X i)) :
    V.Consistent X n ↔ (V.bracket (V.interUpTo X n)).Nonempty := by sorry
