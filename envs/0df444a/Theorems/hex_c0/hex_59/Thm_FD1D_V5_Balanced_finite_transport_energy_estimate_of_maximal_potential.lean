-- Prove2me | Theorems.hex_c0.hex_59.Thm_FD1D_V5_Balanced_finite_transport_energy_estimate_of_maximal_potential
-- name    : FD1D.V5.Balanced.finite_transport_energy_estimate_of_maximal_potential
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:51:39.855824+00:00
-- url     : https://prove2.me/theorems/c0594fb7-932e-425c-8376-ffdf882c3d9d
-- title:
--   Balanced: finite transport energy estimate of maximal potential
-- statement:
--   The V5 master-energy estimate has no endpoint penalty when the initial
--   expected potential globally majorizes every state potential.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Balanced.lean#L251-L312
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Balanced.lean#L251-L312

import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.Balanced
noncomputable section
open scoped BigOperators
variable {L m : ℕ}

theorem FD1D.V5.Balanced.finite_transport_energy_estimate_of_maximal_potential
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 2000 * (L : ℝ) ≤ a)
    (mu0 : FiniteLaw (InventoryState (DyadicNode L) m))
    (hmax : ∀ x : InventoryState (DyadicNode L) m,
      Dynamics.statePotential a x ≤
        mu0.expect (Dynamics.statePotential a))
    (T : ℕ) (hT : 0 < T) :
    (∑ t ∈ Finset.range T,
        ((Dynamics.kernel a ha hm).iterate t mu0).expect
          (Dynamics.stateTransportEnergy a)) / (T : ℝ) ≤
      501 * a ^ 2 / (m : ℝ) ^ 2 := by sorry
