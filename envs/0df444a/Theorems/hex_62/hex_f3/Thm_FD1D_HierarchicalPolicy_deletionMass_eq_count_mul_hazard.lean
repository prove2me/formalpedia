-- Prove2me | Theorems.hex_62.hex_f3.Thm_FD1D_HierarchicalPolicy_deletionMass_eq_count_mul_hazard
-- name    : FD1D.HierarchicalPolicy.deletionMass_eq_count_mul_hazard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:37.543455+00:00
-- url     : https://prove2.me/theorems/62f38046-0a40-4634-8a60-eb6b19e74083
-- title:
--   Hierarchical Policy: deletion Mass eq count mul hazard
-- statement:
--   The Hierarchical Policy construction uses the deletion Mass eq count mul hazard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L162-L166
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L162-L166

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

theorem FD1D.HierarchicalPolicy.deletionMass_eq_count_mul_hazard
    (I : AggregatedInventory L m) (a : ℝ) (d : ℕ) (v : DyadicNode d) :
    deletionMass I a d v =
      (I.count d v : ℝ) * hazard I a d v := by sorry
