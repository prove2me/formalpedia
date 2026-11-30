-- Prove2me | Theorems.hex_4f.hex_5f.Thm_Scott1980_Neighborhood_U_no_minimal
-- name    : Scott1980.Neighborhood.U_no_minimal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:28:45.153222+00:00
-- url     : https://prove2.me/theorems/4f5f3bc2-7b71-4c82-97a1-a4dee91c46ae
-- title:
--   Neighborhood: U no minimal
-- statement:
--   **Scott's remark after Definition 8.7**: "`U` has no minimal neighbourhoods: every set in `U`
--   can be written as the union of two disjoint sets in `U`." Splitting at the rational midpoint `m`
--   of any interval witnessing `X`'s non-emptiness realizes `X` as `Y ⊔ Z` for `U`-neighbourhoods
--   `Y = X ∩ (-∞, m)`, `Z = X ∩ [m, ∞)`, each a **proper** (non-empty, `≠ X`) subset.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition87.lean#L218-L258
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition87.lean#L218-L258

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

theorem Scott1980.Neighborhood.U_no_minimal {X : Set ℚ} (hX : U.mem X) :
    ∃ Y Z : Set ℚ, U.mem Y ∧ U.mem Z ∧ Y ∩ Z = ∅ ∧ Y ∪ Z = X ∧ Y ≠ X ∧ Z ≠ X := by sorry
