-- Prove2me | Theorems.hex_c4.hex_d1.Thm_FD1D_V5_ContinuousProcess_finite_horizon_expected_joinedTrajectoryCost_le_nine
-- name    : FD1D.V5.ContinuousProcess.finite_horizon_expected_joinedTrajectoryCost_le_nine
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:09:38.794583+00:00
-- url     : https://prove2.me/theorems/c4d1621b-914a-568e-9d55-75bf4e55c8ca
-- title:
--   Continuous Process: finite horizon expected joined Trajectory Cost le nine
-- statement:
--   Manuscript part (ii): scheduled replacement followed by the v5 policy
--   has average expected cost at most `9a/m` once `N ≥ 2m²`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L288-L363
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L288-L363

import Definitions.hex_42.hex_d4.Def_FD1D_V5_TrajectoryBounds
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
import Definitions.hex_8b.hex_e8.Def_FD1D_V5_JoinedTrajectory
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.finite_horizon_expected_joinedTrajectoryCost_le_nine
    {m N : ℕ} (hm : 1 ≤ m) (hN : 2 * m ^ 2 ≤ N)
    (initial : RefreshSupply (treeDepth m) m)
    (demand : Fin m → ℝ)
    (hdemand : ∀ j, demand j ∈ Set.Icc (0 : ℝ) 1) :
    (∫ path : ℕ → ProcessState m,
        joinedTrajectoryAverageCost initial demand
          (parameterA m : ℝ) (by omega) N path
          ∂trajectoryLaw
            (L := treeDepth m) (m := m)
            (parameterA m : ℝ)
            (SupplyConfiguration.canonicalFallback (by omega))) ≤
      9 * (parameterA m : ℝ) / (m : ℝ) := by sorry
