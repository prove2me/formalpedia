-- Prove2me | Theorems.hex_cc.hex_34.Thm_Scott1980_Neighborhood_NeighborhoodSystem_interUpTo_subset
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.interUpTo_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:42.579558+00:00
-- url     : https://prove2.me/theorems/cc34774c-6794-5261-9d2f-f363c7f30842
-- title:
--   Neighborhood System: inter Up To subset
-- statement:
--   The finite intersection is contained in each of its factors: `⋂_{i < n} Xᵢ ⊆ Xⱼ` for
--   `j < n`. (Supporting lemma: this is what makes `⋂_{i < n} Xᵢ` a common lower bound of the
--   sequence, the intuition behind consistency.)
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L166-L176
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L166-L176

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.interUpTo_subset (X : ℕ → Set α) :
    ∀ {n j : ℕ}, j < n → V.interUpTo X n ⊆ X j := by sorry
