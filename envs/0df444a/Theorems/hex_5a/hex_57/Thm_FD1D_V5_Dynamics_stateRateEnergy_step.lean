-- Prove2me | Theorems.hex_5a.hex_57.Thm_FD1D_V5_Dynamics_stateRateEnergy_step
-- name    : FD1D.V5.Dynamics.stateRateEnergy_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:57:32.908678+00:00
-- url     : https://prove2.me/theorems/5a57da77-680d-502b-b88f-a97505b68619
-- title:
--   Dynamics: state Rate Energy step
-- statement:
--   The Dynamics construction uses the state Rate Energy step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L405-L410
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Dynamics.lean#L405-L410

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_eb.hex_bb.Def_FD1D_V5_TreePolicy
import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.stateRateEnergy_step
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (x : InventoryState (DyadicNode L) m)
    {d : ℕ} (hdL : d < L) :
    stateRateEnergy a x d ≤ stateRateEnergy a x (d + 1) := by sorry
