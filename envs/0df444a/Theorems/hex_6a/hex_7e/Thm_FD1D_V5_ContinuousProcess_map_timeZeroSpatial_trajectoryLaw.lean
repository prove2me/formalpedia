-- Prove2me | Theorems.hex_6a.hex_7e.Thm_FD1D_V5_ContinuousProcess_map_timeZeroSpatial_trajectoryLaw
-- name    : FD1D.V5.ContinuousProcess.map_timeZeroSpatial_trajectoryLaw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:40:22.96605+00:00
-- url     : https://prove2.me/theorems/6a7e83e1-6919-5bba-9b80-da3e58dc132c
-- title:
--   Continuous Process: map time Zero Spatial trajectory Law
-- statement:
--   The time-zero spatial vector on the trajectory has the iid continuous law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L100-L118
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L100-L118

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

theorem FD1D.V5.ContinuousProcess.map_timeZeroSpatial_trajectoryLaw
    (a : ℝ) (fallback : Fin m) :
    Measure.map
        (fun path : ℕ → ProcessState m => (path 0).1)
        (trajectoryLaw (L := L) a fallback) =
      initialSpatialLaw m := by sorry
