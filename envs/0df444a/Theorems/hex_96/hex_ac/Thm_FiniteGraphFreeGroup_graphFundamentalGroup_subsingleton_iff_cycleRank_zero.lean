-- Prove2me | Theorems.hex_96.hex_ac.Thm_FiniteGraphFreeGroup_graphFundamentalGroup_subsingleton_iff_cycleRank_zero
-- name    : FiniteGraphFreeGroup.graphFundamentalGroup_subsingleton_iff_cycleRank_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T14:02:34.975764+00:00
-- url     : https://prove2.me/theorems/96ac8f09-4921-5b90-8739-a3b80d1d5eb9
-- title:
--   Finite Graph Free Group: graph Fundamental Group subsingleton iff cycle Rank zero
-- statement:
--   The combinatorial fundamental group is trivial exactly in the tree case.
--
--   Source: https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Consequences.lean#L145-L171
-- source:
--   https://github.com/Arthur742Ramos/GraphCoveringTheory/blob/be06b655ae6d2cfee8fee8033b2ff0f5a4f99bf5/FiniteGraphFreeGroup/Consequences.lean#L145-L171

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

theorem FiniteGraphFreeGroup.graphFundamentalGroup_subsingleton_iff_cycleRank_zero
    {V : Type u} [Quiver.{u} V] [Fintype V] [FiniteQuiver V]
    [WeaklyConnected V] (root : V) :
    Subsingleton (graphFundamentalGroup root) ↔ cycleRank (V := V) = 0 := by sorry
