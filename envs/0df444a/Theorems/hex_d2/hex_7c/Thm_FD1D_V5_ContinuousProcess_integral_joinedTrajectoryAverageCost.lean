-- Prove2me | Theorems.hex_d2.hex_7c.Thm_FD1D_V5_ContinuousProcess_integral_joinedTrajectoryAverageCost
-- name    : FD1D.V5.ContinuousProcess.integral_joinedTrajectoryAverageCost
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:08:25.746835+00:00
-- url     : https://prove2.me/theorems/d27ce0f4-5e4b-5603-a566-bbba655d71ee
-- title:
--   Continuous Process: integral joined Trajectory Average Cost
-- statement:
--   The expectation of the one-path full-horizon cost is exactly initialization
--   cost plus the sum of the trajectory's one-period expected costs.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L231-L284
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L231-L284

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

theorem FD1D.V5.ContinuousProcess.integral_joinedTrajectoryAverageCost
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (a : ℝ) (hm : 0 < m) (N : ℕ) :
    (∫ path : ℕ → ProcessState m,
        joinedTrajectoryAverageCost initial demand a hm N path
          ∂trajectoryLaw (L := L) a
            (SupplyConfiguration.canonicalFallback hm)) =
      (initializationMatchingCost initial demand +
          ∑ t ∈ Finset.range (N - m),
            trajectoryExpectedCost
              (L := L) (m := m) a hm
              (SupplyConfiguration.canonicalFallback hm) t) /
        (N : ℝ) := by sorry
