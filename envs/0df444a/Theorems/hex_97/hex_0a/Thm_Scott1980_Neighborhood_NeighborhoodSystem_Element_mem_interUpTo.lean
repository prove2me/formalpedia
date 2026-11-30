-- Prove2me | Theorems.hex_97.hex_0a.Thm_Scott1980_Neighborhood_NeighborhoodSystem_Element_mem_interUpTo
-- name    : Scott1980.Neighborhood.NeighborhoodSystem.Element.mem_interUpTo
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:10:42.582655+00:00
-- url     : https://prove2.me/theorems/970af7b8-857a-5878-999e-019207d16415
-- title:
--   Element: mem inter Up To
-- statement:
--   A filter (`Element`) is closed under the finite intersection `⋂_{i<n} Xᵢ`: if every factor
--   `Xᵢ` (`i < n`) lies in the filter `x`, so does `interUpTo X n`. Used in Exercises 1.18 and 1.21.
--   Base case `x.master_mem`; inductive step one `x.inter_mem`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L248-L257
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Basic.lean#L248-L257

import Mathlib.Data.Set.Basic
import Mathlib.Order.Hom.Basic
import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open Scott1980.Neighborhood.NeighborhoodSystem
variable {α : Type*} (V : NeighborhoodSystem α)

theorem Scott1980.Neighborhood.NeighborhoodSystem.Element.mem_interUpTo {α : Type*} {V : NeighborhoodSystem α} (x : V.Element)
    (X : ℕ → Set α) :
    ∀ {n : ℕ}, (∀ i, i < n → x.mem (X i)) → x.mem (V.interUpTo X n) := by sorry
