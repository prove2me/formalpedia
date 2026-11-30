-- Prove2me | Theorems.hex_89.hex_62.Thm_FD1D_V5_Dynamics_stationary_expected_drift_eq_remainder
-- name    : FD1D.V5.Dynamics.stationary_expected_drift_eq_remainder
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:18.905747+00:00
-- url     : https://prove2.me/theorems/896231fc-39ba-501d-8a24-87008de877aa
-- title:
--   Dynamics: stationary expected drift eq remainder
-- statement:
--   The Dynamics construction uses the stationary expected drift eq remainder property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Energy.lean#L114-L128
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Energy.lean#L114-L128

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.stationary_expected_drift_eq_remainder
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hμ : (kernel a ha hm).IsStationary μ) :
    μ.expect (stateDrift a) = μ.expect (stateRemainder a) := by sorry
