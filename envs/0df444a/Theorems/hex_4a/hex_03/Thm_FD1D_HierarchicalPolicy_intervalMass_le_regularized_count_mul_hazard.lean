-- Prove2me | Theorems.hex_4a.hex_03.Thm_FD1D_HierarchicalPolicy_intervalMass_le_regularized_count_mul_hazard
-- name    : FD1D.HierarchicalPolicy.intervalMass_le_regularized_count_mul_hazard
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:47:22.21098+00:00
-- url     : https://prove2.me/theorems/4a0394d3-a83c-40b0-9e57-1e242b9f2f2f
-- title:
--   Hierarchical Policy: interval Mass le regularized count mul hazard
-- statement:
--   Equation (5), now available at every policy node.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L366-L384
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L366-L384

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

theorem FD1D.HierarchicalPolicy.intervalMass_le_regularized_count_mul_hazard
    (I : AggregatedInventory L m) {a : ℝ}
    (ha : 0 < a) (hm : 0 < m) {d : ℕ} (hdL : d ≤ L)
    (v : DyadicNode d) :
    intervalMass d v ≤
      (inventory I d v + a) * hazard I a d v := by sorry
