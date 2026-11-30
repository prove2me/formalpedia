-- Prove2me | Theorems.hex_6b.hex_ea.Thm_FD1D_V5_ContinuousProcess_joinedInitializationTerminal_countState
-- name    : FD1D.V5.ContinuousProcess.joinedInitializationTerminal_countState
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:45:51.898764+00:00
-- url     : https://prove2.me/theorems/6bea70b3-e692-57cb-bde0-7f7712ab8d4d
-- title:
--   Continuous Process: joined Initialization Terminal count State
-- statement:
--   The terminal initialized count is the time-zero count of the same path.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L92-L97
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L92-L97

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

theorem FD1D.V5.ContinuousProcess.joinedInitializationTerminal_countState
    (initial : RefreshSupply L m)
    (path : ℕ → ProcessState m) :
    (joinedInitializationTerminal initial path).countState =
      spatialCount L (path 0).1 := by sorry
