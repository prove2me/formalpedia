-- Prove2me | Theorems.hex_d6.hex_0e.Thm_FD1D_V5_Dynamics_stateRemainder_le_sum_rateEnergy
-- name    : FD1D.V5.Dynamics.stateRemainder_le_sum_rateEnergy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:20.341221+00:00
-- url     : https://prove2.me/theorems/d60ecd04-68ec-41c7-97d6-9ca46c6248d2
-- title:
--   Dynamics: state Remainder le sum rate Energy
-- statement:
--   The Dynamics construction uses the state Remainder le sum rate Energy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L438-L456
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L438-L456

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.stateRemainder_le_sum_rateEnergy
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m) :
    stateRemainder a x ≤
      ∑ d ∈ Finset.range L, stateRateEnergy a x (d + 1) := by sorry
