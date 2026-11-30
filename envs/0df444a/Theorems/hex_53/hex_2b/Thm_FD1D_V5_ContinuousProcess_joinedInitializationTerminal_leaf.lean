-- Prove2me | Theorems.hex_53.hex_2b.Thm_FD1D_V5_ContinuousProcess_joinedInitializationTerminal_leaf
-- name    : FD1D.V5.ContinuousProcess.joinedInitializationTerminal_leaf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:44:42.696001+00:00
-- url     : https://prove2.me/theorems/532b5b95-9a2a-5086-8b1c-acbc115361ec
-- title:
--   Continuous Process: joined Initialization Terminal leaf
-- statement:
--   The terminal initialized leaf labels are the labels of the time-zero path coordinates.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L83-L88
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L83-L88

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

theorem FD1D.V5.ContinuousProcess.joinedInitializationTerminal_leaf
    (initial : RefreshSupply L m)
    (path : ℕ → ProcessState m) :
    (joinedInitializationTerminal initial path).leaf =
      spatialLeaves L (path 0).1 := by sorry
