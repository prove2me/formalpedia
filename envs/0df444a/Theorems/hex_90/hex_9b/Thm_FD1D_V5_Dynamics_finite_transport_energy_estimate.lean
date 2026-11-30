-- Prove2me | Theorems.hex_90.hex_9b.Thm_FD1D_V5_Dynamics_finite_transport_energy_estimate
-- name    : FD1D.V5.Dynamics.finite_transport_energy_estimate
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:58:30.248352+00:00
-- url     : https://prove2.me/theorems/909bb079-9c72-5003-a39a-b832151fe231
-- title:
--   Dynamics: finite transport energy estimate
-- statement:
--   The finite-horizon bound on average transport energy.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Energy.lean#L265-L326
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Energy.lean#L265-L326

import Definitions.hex_2d.hex_7e.Def_FD1D_V5_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_c1.hex_f5.Def_FD1D_V5_Energy
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Dynamics
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Dynamics.finite_transport_energy_estimate
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 2000 * (L : ℝ) ≤ a)
    (hbudget : Real.log (1 + 2 * (m : ℝ) / a) ≤ a / 2000)
    (μ₀ : FiniteLaw (InventoryState (DyadicNode L) m))
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((kernel a ha hm).iterate t μ₀).expect
          (stateTransportEnergy a)) / (T : ℝ) ≤
      501 * a ^ 2 / (m : ℝ) ^ 2 + a ^ 2 / (2 * (T : ℝ)) := by sorry
