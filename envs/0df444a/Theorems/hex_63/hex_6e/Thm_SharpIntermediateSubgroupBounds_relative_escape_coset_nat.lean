-- Prove2me | Theorems.hex_63.hex_6e.Thm_SharpIntermediateSubgroupBounds_relative_escape_coset_nat
-- name    : SharpIntermediateSubgroupBounds.relative_escape_coset_nat
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T05:51:42.249983+00:00
-- url     : https://prove2.me/theorems/636e1824-5626-487f-8faa-d1bc8f7451e9
-- title:
--   Sharp Intermediate Subgroup Bounds: relative escape coset nat
-- statement:
--   Denominator-cleared natural-number form of the literal coset escape
--   theorem.
--
--   Source: https://github.com/sebastienpalcoux/sharp-intermediate-subgroup-bounds/blob/522d6dfcb5d25d47455375e3df0f8a561b7b780b/SharpIntermediateSubgroupBounds/Escape.lean#L954-L976
-- source:
--   https://github.com/sebastienpalcoux/sharp-intermediate-subgroup-bounds/blob/522d6dfcb5d25d47455375e3df0f8a561b7b780b/SharpIntermediateSubgroupBounds/Escape.lean#L954-L976

import Definitions.hex_e6.hex_6c.Def_SharpIntermediateSubgroupBounds_Tree
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Coset.Card
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Order
import Mathlib.Tactic.Ring
import Definitions.hex_1c.hex_38.Def_SharpIntermediateSubgroupBounds_Escape
set_option autoImplicit true
open SharpIntermediateSubgroupBounds
open scoped BigOperators
noncomputable section
universe u
variable {G : Type u} [Group G] [Fintype G]
attribute [local instance] SharpIntermediateSubgroupBounds.subgroupDecidableEq

theorem SharpIntermediateSubgroupBounds.relative_escape_coset_nat {H K : Subgroup G}
    (hn : 1 < H.index) (hHK : H ≤ K) {r : ℕ}
    (hhi : H.relIndex K < H.index.minFac ^ (r + 1)) :
    gammaNum H.index.minFac r * H.relIndex K ^ r ≤
      gammaDen H.index.minFac r * Nat.card (CosetRelGen H K r) := by sorry
