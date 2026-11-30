-- Prove2me | Theorems.hex_aa.hex_89.Thm_FD1D_HierarchicalPolicy_deletionMass_nonneg
-- name    : FD1D.HierarchicalPolicy.deletionMass_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:34:20.985736+00:00
-- url     : https://prove2.me/theorems/aa8961d1-d6bc-427e-b7cb-52c5c0d24292
-- title:
--   Hierarchical Policy: deletion Mass nonneg
-- statement:
--   The Hierarchical Policy construction uses the deletion Mass nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L215-L219
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Policy.lean#L215-L219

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

theorem FD1D.HierarchicalPolicy.deletionMass_nonneg (I : AggregatedInventory L m)
    {a : ℝ} (ha : 0 < a) (hm : 0 < m)
    {d : ℕ} (hdL : d ≤ L) (v : DyadicNode d) :
    0 ≤ deletionMass I a d v := by sorry
