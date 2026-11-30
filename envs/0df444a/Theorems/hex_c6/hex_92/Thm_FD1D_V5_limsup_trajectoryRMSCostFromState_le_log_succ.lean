-- Prove2me | Theorems.hex_c6.hex_92.Thm_FD1D_V5_limsup_trajectoryRMSCostFromState_le_log_succ
-- name    : FD1D.V5.limsup_trajectoryRMSCostFromState_le_log_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:51:04.123638+00:00
-- url     : https://prove2.me/theorems/c692d7d6-0520-590a-a5d0-5bd224e4ba38
-- title:
--   V5: limsup trajectory RMSCost From State le log succ
-- statement:
--   Natural-log form of manuscript part (i), from any fixed initial inventory.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Main.lean#L31-L69
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/Main.lean#L31-L69

import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
import Definitions.hex_a6.hex_38.Def_FD1D_V5_Balanced
import Definitions.hex_a9.hex_00.Def_FD1D_V5_Complexity
import Definitions.hex_85.hex_58.Def_FD1D_V5_Main
set_option autoImplicit true
open FD1D FD1D.V5
noncomputable section
open Filter MeasureTheory
open scoped BigOperators Topology

theorem FD1D.V5.limsup_trajectoryRMSCostFromState_le_log_succ
    {m : ℕ} (hm : 2 ≤ m) (s0 : SpatialState m) :
    Filter.limsup
        (ContinuousProcess.trajectoryRMSCostFromState m (by omega) s0)
        atTop ≤
      universalConstant * Real.log ((m + 1 : ℕ) : ℝ) / (m : ℝ) := by sorry
