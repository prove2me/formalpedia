-- Prove2me | Theorems.hex_97.hex_04.Thm_FD1D_V5_ContinuousProcess_refresh_coordinateRefreshSupply_location
-- name    : FD1D.V5.ContinuousProcess.refresh_coordinateRefreshSupply_location
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:07:20.138124+00:00
-- url     : https://prove2.me/theorems/97041ef2-3bdc-55bc-95b5-05e9d6310bee
-- title:
--   Continuous Process: refresh coordinate Refresh Supply location
-- statement:
--   The Continuous Process construction uses the refresh coordinate Refresh Supply location property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L44-L47
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L44-L47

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

theorem FD1D.V5.ContinuousProcess.refresh_coordinateRefreshSupply_location
    (initial : RefreshSupply L m) (s : SpatialState m) (j : Fin m) :
    (initial.refresh (coordinateRefreshSupply L s) m).location j = s j := by sorry
