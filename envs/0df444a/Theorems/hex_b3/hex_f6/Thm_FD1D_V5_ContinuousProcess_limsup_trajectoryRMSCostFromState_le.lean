-- Prove2me | Theorems.hex_b3.hex_f6.Thm_FD1D_V5_ContinuousProcess_limsup_trajectoryRMSCostFromState_le
-- name    : FD1D.V5.ContinuousProcess.limsup_trajectoryRMSCostFromState_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:03:59.167983+00:00
-- url     : https://prove2.me/theorems/b3f6d1ce-1ff1-5fec-b1fe-602c46fa7fcf
-- title:
--   Continuous Process: limsup trajectory RMSCost From State le
-- statement:
--   Manuscript part (i), with the explicit proof constant `8.5`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TrajectoryBounds.lean#L104-L130
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/TrajectoryBounds.lean#L104-L130

import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
import Definitions.hex_66.hex_0a.Def_FD1D_V5_CostBounds
import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
set_option autoImplicit true
open FD1D FD1D.V5 FD1D.V5.ContinuousProcess
noncomputable section
open Set MeasureTheory ProbabilityTheory Filter
open scoped BigOperators ENNReal ProbabilityTheory Topology
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.limsup_trajectoryRMSCostFromState_le
    {m : ℕ} (hm : 1 ≤ m) (s₀ : SpatialState m) :
    Filter.limsup (trajectoryRMSCostFromState m hm s₀) atTop ≤
      (17 / 2) * (parameterA m : ℝ) / (m : ℝ) := by sorry
