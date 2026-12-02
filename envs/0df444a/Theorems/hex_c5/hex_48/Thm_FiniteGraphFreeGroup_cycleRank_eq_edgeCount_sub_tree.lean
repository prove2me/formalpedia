-- Prove2me | Theorems.hex_c5.hex_48.Thm_FiniteGraphFreeGroup_cycleRank_eq_edgeCount_sub_tree
-- name    : FiniteGraphFreeGroup.cycleRank_eq_edgeCount_sub_tree
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:02:22.833004+00:00
-- url     : https://prove2.me/theorems/c548805e-8cbd-5ef2-8f2b-a7d02fac4ad5
-- title:
--   Finite Graph Free Group: cycle Rank eq edge Count sub tree
-- statement:
--   The Finite Graph Free Group construction uses the cycle Rank eq edge Count sub tree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Consequences.lean#L119-L126
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Consequences.lean#L119-L126

import Mathlib.GroupTheory.FreeAbelianGroup
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences
set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver FreeGroup
noncomputable section
universe u
open FiniteGraphFreeGroup

theorem FiniteGraphFreeGroup.cycleRank_eq_edgeCount_sub_tree {V : Type u} [Quiver.{u} V]
    [Fintype V] [FiniteQuiver V] [WeaklyConnected V] (root : V) :
    cycleRank (V := V) = edgeCount (V := V) - (vertexCount (V := V) - 1) := by sorry
