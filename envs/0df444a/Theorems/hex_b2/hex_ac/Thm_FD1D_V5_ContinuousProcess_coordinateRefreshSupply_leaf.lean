-- Prove2me | Theorems.hex_b2.hex_ac.Thm_FD1D_V5_ContinuousProcess_coordinateRefreshSupply_leaf
-- name    : FD1D.V5.ContinuousProcess.coordinateRefreshSupply_leaf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:42:19.752146+00:00
-- url     : https://prove2.me/theorems/b2acedfd-a60d-531e-b379-39c742d5fed2
-- title:
--   Continuous Process: coordinate Refresh Supply leaf
-- statement:
--   The Continuous Process construction uses the coordinate Refresh Supply leaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L39-L42
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L39-L42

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

theorem FD1D.V5.ContinuousProcess.coordinateRefreshSupply_leaf
    (L : ℕ) (s : SpatialState m) :
    (coordinateRefreshSupply L s).leaf = spatialLeaves L s := by sorry

attribute [defeq] FD1D.V5.ContinuousProcess.coordinateRefreshSupply_leaf
