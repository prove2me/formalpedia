-- Prove2me | Theorems.hex_a9.hex_99.Thm_FD1D_HierarchicalPolicy_sum_deletionMass
-- name    : FD1D.HierarchicalPolicy.sum_deletionMass
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:36:13.29254+00:00
-- url     : https://prove2.me/theorems/a999a531-a395-4696-8a97-7942da134694
-- title:
--   Hierarchical Policy: sum deletion Mass
-- statement:
--   At every complete level, the deletion masses form a probability vector.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L222-L231
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L222-L231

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

theorem FD1D.HierarchicalPolicy.sum_deletionMass (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (hm : 0 < m)
    {d : ℕ} (hdL : d ≤ L) :
    ∑ v, deletionMass I a d v = 1 := by sorry
