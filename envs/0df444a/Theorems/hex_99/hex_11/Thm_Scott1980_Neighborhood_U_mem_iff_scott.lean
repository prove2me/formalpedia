-- Prove2me | Theorems.hex_99.hex_11.Thm_Scott1980_Neighborhood_U_mem_iff_scott
-- name    : Scott1980.Neighborhood.U_mem_iff_scott
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:34:29.419456+00:00
-- url     : https://prove2.me/theorems/9911b226-814b-4d53-9b84-1469192043c3
-- title:
--   Neighborhood: U mem iff scott
-- statement:
--   **`U` really is Scott's literal family**: a set is a `U`-neighbourhood iff it is presentable
--   by a list of intervals `[r,s)` individually satisfying Scott's bounds `0 ≤ r < s ≤ 1`, and is
--   non-empty. Reconciles the bookkeeping-free encoding of `U` above with Definition 8.7 verbatim.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition87.lean#L169-L187
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition87.lean#L169-L187

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Lattice
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Order.CompleteLattice.Finset
import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.U_mem_iff_scott {X : Set ℚ} :
    U.mem X ↔ ∃ L : List (ℚ × ℚ), (∀ p ∈ L, (0 : ℚ) ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ 1) ∧
      X = presentedIntervals L ∧ X.Nonempty := by sorry
