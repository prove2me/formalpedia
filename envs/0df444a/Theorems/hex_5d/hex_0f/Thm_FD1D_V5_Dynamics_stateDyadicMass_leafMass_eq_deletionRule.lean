-- Prove2me | Theorems.hex_5d.hex_0f.Thm_FD1D_V5_Dynamics_stateDyadicMass_leafMass_eq_deletionRule
-- name    : FD1D.V5.Dynamics.stateDyadicMass_leafMass_eq_deletionRule
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:35:55.970286+00:00
-- url     : https://prove2.me/theorems/5d0f7aab-badb-596c-92b8-02b51d9a98c7
-- title:
--   Dynamics: state Dyadic Mass leaf Mass eq deletion Rule
-- statement:
--   The Dynamics construction uses the state Dyadic Mass leaf Mass eq deletion Rule property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L35-L40
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Process.lean#L35-L40

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_2b.hex_4d.Def_FD1D_UniformArrival
import Definitions.hex_1c.hex_53.Def_FD1D_Realization
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Theorems.hex_a3.hex_15.Thm_FD1D_HierarchicalDynamics_stateDyadicMass_leafMass_eq_deletionRule
import Theorems.hex_f7.hex_cc.Thm_FD1D_V5_Transport_stateDyadicMass_leafMass_eq_deletionRule

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory
open FD1D.V5 FD1D.V5.Dynamics
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.stateDyadicMass_leafMass_eq_deletionRule
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) (w : DyadicNode L) :
    (stateDyadicMass a x).leafMass w =
      (deletionRule a ha hm).prob x w := by sorry
