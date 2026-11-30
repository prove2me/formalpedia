-- Prove2me | Theorems.hex_83.hex_5e.Thm_FD1D_HierarchicalDynamics_stationary_expected_hazard_bound
-- name    : FD1D.HierarchicalDynamics.stationary_expected_hazard_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:35.265691+00:00
-- url     : https://prove2.me/theorems/835eb308-31dd-444c-a0d7-752888812da6
-- title:
--   Hierarchical Dynamics: stationary expected hazard bound
-- statement:
--   Equation (11) for an actual stationary law of the concrete hierarchical
--   count kernel.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bounds.lean#L72-L124
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/Bounds.lean#L72-L124

import Definitions.hex_dd.hex_62.Def_FD1D_Dynamics
import Definitions.hex_4d.hex_ae.Def_FD1D_Expectations
import Definitions.hex_f0.hex_0d.Def_FD1D_Bounds
set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
open FD1D.HierarchicalDynamics
variable {L m : ℕ}

theorem FD1D.HierarchicalDynamics.stationary_expected_hazard_bound
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (haL : 200 * (L : ℝ) ≤ a)
    (μ : FiniteLaw (InventoryState (DyadicNode L) m))
    (hμ : (kernel a ha hm).IsStationary μ) :
    μ.expect (fun x => stateHazardEnergy a x L) ≤
      206 / (3 * (m : ℝ) ^ 2) := by sorry
