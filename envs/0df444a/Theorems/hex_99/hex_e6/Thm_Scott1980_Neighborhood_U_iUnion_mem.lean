-- Prove2me | Theorems.hex_99.hex_e6.Thm_Scott1980_Neighborhood_U_iUnion_mem
-- name    : Scott1980.Neighborhood.U_iUnion_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:29:52.887136+00:00
-- url     : https://prove2.me/theorems/99e6d7ea-6a3a-5dc8-80c7-6f9ae703434a
-- title:
--   Neighborhood: U i Union mem
-- statement:
--   **`U` is closed under finite (`Fintype`-indexed) unions**, as long as the result is
--   non-empty: if every `f i` is either empty or a `U`-neighbourhood, so is `⋃ i, f i` (given it is
--   non-empty). Proved by folding `U_union_mem` over `Finset.univ` (`Finset.induction_on`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition87.lean#L288-L300
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition87.lean#L288-L300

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

theorem Scott1980.Neighborhood.U_iUnion_mem {ι : Type*} [Fintype ι] {f : ι → Set ℚ} (hf : ∀ i, f i = ∅ ∨ U.mem (f i))
    (hne : (⋃ i, f i).Nonempty) : U.mem (⋃ i, f i) := by sorry
