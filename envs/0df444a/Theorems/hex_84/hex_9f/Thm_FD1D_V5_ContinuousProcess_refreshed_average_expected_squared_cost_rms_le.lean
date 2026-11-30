-- Prove2me | Theorems.hex_84.hex_9f.Thm_FD1D_V5_ContinuousProcess_refreshed_average_expected_squared_cost_rms_le
-- name    : FD1D.V5.ContinuousProcess.refreshed_average_expected_squared_cost_rms_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:04:12.996779+00:00
-- url     : https://prove2.me/theorems/849ff9bc-2da1-5f75-b2a9-4dffd9c5146c
-- title:
--   Continuous Process: refreshed average expected squared cost rms le
-- statement:
--   The concrete refreshed trajectory inherits the count-chain average RMS
--   bound.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TrajectoryBounds.lean#L134-L155
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TrajectoryBounds.lean#L134-L155

import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.ContinuousProcess
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory Topology
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.refreshed_average_expected_squared_cost_rms_le
    {m T : ℕ} (hm : 1 ≤ m) (hT : m ^ 2 ≤ T) :
    Real.sqrt
        ((∑ t ∈ Finset.range T,
          trajectoryExpectedSquaredCost
            (L := treeDepth m) (m := m) (parameterA m : ℝ) (by omega)
            (SupplyConfiguration.canonicalFallback (by omega)) t) /
          (T : ℝ)) ≤
      (17 / 2) * (parameterA m : ℝ) / (m : ℝ) := by sorry
