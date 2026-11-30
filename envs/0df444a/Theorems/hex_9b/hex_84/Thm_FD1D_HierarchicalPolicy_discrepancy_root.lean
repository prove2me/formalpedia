-- Prove2me | Theorems.hex_9b.hex_84.Thm_FD1D_HierarchicalPolicy_discrepancy_root
-- name    : FD1D.HierarchicalPolicy.discrepancy_root
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:51:04.884848+00:00
-- url     : https://prove2.me/theorems/9b84871e-b3e6-4eba-9cc5-1b405626dfc5
-- title:
--   Hierarchical Policy: discrepancy root
-- statement:
--   The Hierarchical Policy construction uses the discrepancy root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L261-L266
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L261-L266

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

theorem FD1D.HierarchicalPolicy.discrepancy_root (I : AggregatedInventory L m) {a : ℝ}
    (_ha : 0 < a) (hm : 0 < m) :
    discrepancy I a 0 dyadicRoot = 0 := by sorry
