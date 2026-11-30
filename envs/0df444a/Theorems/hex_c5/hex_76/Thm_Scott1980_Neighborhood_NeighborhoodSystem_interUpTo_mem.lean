-- Prove2me | Theorems.hex_c5.hex_76.Thm_Scott1980_Neighborhood_NeighborhoodSystem_interUpTo_mem
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.interUpTo_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:01:20.849352+00:00
-- url     : https://prove2.me/theorems/c57687fd-408a-5aa0-988c-861d2906ea2f
-- title:
--   Neighborhood System: inter Up To mem
-- statement:
--   **Theorem 1.1c (extension of the intersection property).** Scott: "from (ii), we can
--   extend the intersection property to any finite sequence." If `Xᵢ ∈ 𝒟` for every `i < n`
--   and the sequence is consistent, then the finite intersection `⋂_{i < n} Xᵢ` is again a
--   neighbourhood (`∈ 𝒟`). Proved by induction on `n`; the inductive step is one application of
--   condition (ii).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L190-L207
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L190-L207

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.interUpTo_mem (X : ℕ → Set α) :
    ∀ {n : ℕ}, (∀ i, i < n → V.mem (X i)) → V.Consistent X n →
      V.mem (V.interUpTo X n) := by sorry
