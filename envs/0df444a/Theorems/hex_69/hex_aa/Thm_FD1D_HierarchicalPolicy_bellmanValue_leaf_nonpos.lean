-- Prove2me | Theorems.hex_69.hex_aa.Thm_FD1D_HierarchicalPolicy_bellmanValue_leaf_nonpos
-- name    : FD1D.HierarchicalPolicy.bellmanValue_leaf_nonpos
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:00:02.464039+00:00
-- url     : https://prove2.me/theorems/69aa3c05-d9ca-4fa7-a5c4-8578152c92d4
-- title:
--   Hierarchical Policy: bellman Value leaf nonpos
-- statement:
--   The Hierarchical Policy construction uses the bellman Value leaf nonpos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L768-L785
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L768-L785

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

theorem FD1D.HierarchicalPolicy.bellmanValue_leaf_nonpos
    (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m) (v : DyadicNode L) :
    bellmanValue I a L v ≤ 0 := by sorry
