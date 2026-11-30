-- Prove2me | Theorems.hex_a5.hex_f3.Thm_FD1D_V5_ContinuousProcess_joinedTrajectoryAverageCost_integrable
-- name    : FD1D.V5.ContinuousProcess.joinedTrajectoryAverageCost_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:41:15.274555+00:00
-- url     : https://prove2.me/theorems/a5f34942-4b72-5aa5-910c-1991d2c1a671
-- title:
--   Continuous Process: joined Trajectory Average Cost integrable
-- statement:
--   The joined full-horizon path cost is integrable.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L191-L225
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L191-L225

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

theorem FD1D.V5.ContinuousProcess.joinedTrajectoryAverageCost_integrable
    (initial : RefreshSupply L m) (demand : Fin m → ℝ)
    (a : ℝ) (hm : 0 < m) (N : ℕ) :
    Integrable
      (joinedTrajectoryAverageCost initial demand a hm N)
      (trajectoryLaw (L := L) a
        (SupplyConfiguration.canonicalFallback hm)) := by sorry
