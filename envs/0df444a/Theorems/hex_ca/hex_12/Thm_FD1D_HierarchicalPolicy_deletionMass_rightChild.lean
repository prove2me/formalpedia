-- Prove2me | Theorems.hex_ca.hex_12.Thm_FD1D_HierarchicalPolicy_deletionMass_rightChild
-- name    : FD1D.HierarchicalPolicy.deletionMass_rightChild
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:41:59.441543+00:00
-- url     : https://prove2.me/theorems/ca12a9e1-b4f5-4eba-b029-521de1be692b
-- title:
--   Hierarchical Policy: deletion Mass right Child
-- statement:
--   The Hierarchical Policy construction uses the deletion Mass right Child property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L184-L198
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L184-L198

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

theorem FD1D.HierarchicalPolicy.deletionMass_rightChild (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (d : ℕ) (hdL : d < L)
    (v : DyadicNode d) :
    deletionMass I a (d + 1) (rightChild v) =
      deletionMass I a d v * splitRight I a d v := by sorry
