-- Prove2me | Theorems.hex_b8.hex_04.Thm_FD1D_V5_Dynamics_stateDrift_lower_bound
-- name    : FD1D.V5.Dynamics.stateDrift_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:18:01.963127+00:00
-- url     : https://prove2.me/theorems/b8045338-8fd6-59e6-9105-f7984e90b518
-- title:
--   Dynamics: state Drift lower bound
-- statement:
--   The Dynamics construction uses the state Drift lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L395-L403
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L395-L403

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Theorems.hex_3e.hex_1f.Thm_FD1D_HierarchicalDynamics_stateDrift_lower_bound

set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.stateDrift_lower_bound
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    stateDrift a x ≥
      a / 1000 * stateRateEnergy a x L +
        stateTransportEnergy a x / (1000 * a) -
        501 * a / (1000 * (m : ℝ) ^ 2) := by sorry
