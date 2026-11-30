-- Prove2me | Theorems.hex_7c.hex_85.Thm_FD1D_V5_stationary_sqrt_expected_squaredCostEnvelope_le
-- name    : FD1D.V5.stationary_sqrt_expected_squaredCostEnvelope_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:41:28.749535+00:00
-- url     : https://prove2.me/theorems/7c859786-0663-51b6-9c25-027d44f73ff0
-- title:
--   V5: stationary sqrt expected squared Cost Envelope le
-- statement:
--   The stationary count-state RMS envelope is strictly below `8.5 a/m`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/CostBounds.lean#L155-L210
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/CostBounds.lean#L155-L210

import Definitions.hex_13.hex_0a.Def_FD1D_V5_SquaredCost
import Definitions.hex_18.hex_63.Def_FD1D_V5_Parameters
import Definitions.hex_05.hex_2d.Def_FD1D_FiniteConvergence
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
set_option autoImplicit true
open FD1D FD1D.V5
noncomputable section
open Filter
open MeasureTheory
open scoped BigOperators Topology
variable {L m : ℕ}

theorem FD1D.V5.stationary_sqrt_expected_squaredCostEnvelope_le
    {m : ℕ} (hm : 1 ≤ m)
    (pi : FiniteLaw
      (InventoryState (DyadicNode (treeDepth m)) m))
    (hpi : (parameterizedKernel m hm).IsStationary pi) :
    Real.sqrt (pi.expect (parameterizedSquaredCostEnvelope m)) ≤
      (17 / 2) * (parameterA m : ℝ) / (m : ℝ) := by sorry
