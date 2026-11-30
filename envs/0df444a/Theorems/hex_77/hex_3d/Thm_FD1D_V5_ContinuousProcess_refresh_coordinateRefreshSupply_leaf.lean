-- Prove2me | Theorems.hex_77.hex_3d.Thm_FD1D_V5_ContinuousProcess_refresh_coordinateRefreshSupply_leaf
-- name    : FD1D.V5.ContinuousProcess.refresh_coordinateRefreshSupply_leaf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:53:48.599218+00:00
-- url     : https://prove2.me/theorems/773d41b3-2db8-41d2-af80-e8d7df6cc380
-- title:
--   Continuous Process: refresh coordinate Refresh Supply leaf
-- statement:
--   The Continuous Process construction uses the refresh coordinate Refresh Supply leaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L49-L53
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L49-L53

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

theorem FD1D.V5.ContinuousProcess.refresh_coordinateRefreshSupply_leaf
    (initial : RefreshSupply L m) (s : SpatialState m) :
    (initial.refresh (coordinateRefreshSupply L s) m).leaf =
      spatialLeaves L s := by sorry
