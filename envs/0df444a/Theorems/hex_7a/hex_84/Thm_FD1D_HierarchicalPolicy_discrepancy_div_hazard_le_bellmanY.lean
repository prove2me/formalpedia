-- Prove2me | Theorems.hex_7a.hex_84.Thm_FD1D_HierarchicalPolicy_discrepancy_div_hazard_le_bellmanY
-- name    : FD1D.HierarchicalPolicy.discrepancy_div_hazard_le_bellmanY
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:38.499372+00:00
-- url     : https://prove2.me/theorems/7a8437a5-dd5a-4125-84bc-50ac2a001f9d
-- title:
--   Hierarchical Policy: discrepancy div hazard le bellman Y
-- statement:
--   The Hierarchical Policy construction uses the discrepancy div hazard le bellman Y property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L410-L427
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L410-L427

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

theorem FD1D.HierarchicalPolicy.discrepancy_div_hazard_le_bellmanY
    (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    discrepancy I a d v / hazard I a d v ≤ bellmanY I a d v := by sorry
