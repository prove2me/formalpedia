-- Prove2me | Theorems.hex_ce.hex_ba.Thm_FD1D_V5_ContinuousProcess_pathProcessCost_integrable
-- name    : FD1D.V5.ContinuousProcess.pathProcessCost_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:49:53.681563+00:00
-- url     : https://prove2.me/theorems/ceba1f60-3a61-589e-b501-33ff80e0d883
-- title:
--   Continuous Process: path Process Cost integrable
-- statement:
--   A main-period path cost is integrable on the continuous trajectory law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L162-L175
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/JoinedTrajectory.lean#L162-L175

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

theorem FD1D.V5.ContinuousProcess.pathProcessCost_integrable
    (a : ℝ) (fallback : Fin m) (t : ℕ) :
    Integrable
      (fun path : ℕ → ProcessState m =>
        processCost L a fallback (path t))
      (trajectoryLaw (L := L) a fallback) := by sorry
