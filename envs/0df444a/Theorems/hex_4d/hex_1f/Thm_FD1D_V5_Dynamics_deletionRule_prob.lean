-- Prove2me | Theorems.hex_4d.hex_1f.Thm_FD1D_V5_Dynamics_deletionRule_prob
-- name    : FD1D.V5.Dynamics.deletionRule_prob
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T08:32:53.135808+00:00
-- url     : https://prove2.me/theorems/4d1f9474-f29a-581b-aef4-1f6a6a64a72c
-- title:
--   Dynamics: deletion Rule prob
-- statement:
--   The Dynamics construction uses the deletion Rule prob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L55-L60
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L55-L60

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_97.hex_2b.Thm_FD1D_HierarchicalDynamics_deletionRule_prob
attribute [local simp] FD1D.HierarchicalDynamics.deletionRule_prob


set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.deletionRule_prob
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (deletionRule a ha hm).prob x w =
      TreePolicy.deletionMass (aggregatedInventory x) a L w := by sorry

attribute [defeq] FD1D.V5.Dynamics.deletionRule_prob
