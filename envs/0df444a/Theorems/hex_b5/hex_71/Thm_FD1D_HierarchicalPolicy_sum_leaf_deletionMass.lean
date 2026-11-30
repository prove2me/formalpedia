-- Prove2me | Theorems.hex_b5.hex_71.Thm_FD1D_HierarchicalPolicy_sum_leaf_deletionMass
-- name    : FD1D.HierarchicalPolicy.sum_leaf_deletionMass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:14.400943+00:00
-- url     : https://prove2.me/theorems/b571e1be-4c80-581e-8517-4a88fcc00d6c
-- title:
--   Hierarchical Policy: sum leaf deletion Mass
-- statement:
--   The Hierarchical Policy construction uses the sum leaf deletion Mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L238-L241
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L238-L241

import Definitions.hex_d2.hex_be.Def_FD1D_Hazard
import Definitions.hex_82.hex_8c.Def_FD1D_Tree
import Definitions.hex_c6.hex_bf.Def_FD1D_Bellman
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
set_option autoImplicit true
open FD1D
noncomputable section
open FD1D.HierarchicalPolicy
open LocalHazard
variable {L m : ℕ}

theorem FD1D.HierarchicalPolicy.sum_leaf_deletionMass (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (hm : 0 < m) :
    ∑ v : DyadicNode L, deletionMass I a L v = 1 := by sorry
