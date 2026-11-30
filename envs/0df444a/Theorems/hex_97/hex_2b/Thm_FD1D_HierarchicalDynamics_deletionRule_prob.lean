-- Prove2me | Theorems.hex_97.hex_2b.Thm_FD1D_HierarchicalDynamics_deletionRule_prob
-- name    : FD1D.HierarchicalDynamics.deletionRule_prob
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T06:15:05.56991+00:00
-- url     : https://prove2.me/theorems/972be8cb-00ce-4387-b8bb-caecd3c48b5e
-- title:
--   Hierarchical Dynamics: deletion Rule prob
-- statement:
--   The Hierarchical Dynamics construction uses the deletion Rule prob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L77-L82
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Dynamics.lean#L77-L82

import Definitions.hex_f5.hex_af.Def_FD1D_Markov
import Definitions.hex_c9.hex_18.Def_FD1D_Policy
import Definitions.hex_00.hex_49.Def_FD1D_Potential
import Definitions.hex_63.hex_5c.Def_FD1D_PotentialBounds
import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.deletionRule_prob
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (deletionRule a ha hm).prob x w =
      HierarchicalPolicy.deletionMass (aggregatedInventory x) a L w := by sorry

attribute [defeq] FD1D.HierarchicalDynamics.deletionRule_prob
