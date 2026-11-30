-- Prove2me | Theorems.hex_49.hex_4a.Thm_Scott1980_Neighborhood_NeighborhoodSystem_Element_mem_interUpTo_iff
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.Element.mem_interUpTo_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:30:39.162708+00:00
-- url     : https://prove2.me/theorems/494a32f5-57d6-52a8-a000-5c42a86dcd33
-- title:
--   Element: mem inter Up To iff
-- statement:
--   Membership of the finite intersection in a filter, as a biconditional (given all factors
--   are neighbourhoods). `→` is upward closure along `interUpTo X n ⊆ Xᵢ` (`interUpTo_subset`); `←`
--   is `Element.mem_interUpTo`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L262-L268
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L262-L268

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.Element.mem_interUpTo_iff {α : Type*} {V : NeighborhoodSystem α} (x : V.Element)
    (X : ℕ → Set α) {n : ℕ} (hX : ∀ i, i < n → V.mem (X i)) :
    x.mem (V.interUpTo X n) ↔ ∀ i, i < n → x.mem (X i) := by sorry
