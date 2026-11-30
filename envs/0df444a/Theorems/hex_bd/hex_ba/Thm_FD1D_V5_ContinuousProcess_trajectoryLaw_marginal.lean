-- Prove2me | Theorems.hex_bd.hex_ba.Thm_FD1D_V5_ContinuousProcess_trajectoryLaw_marginal
-- name    : FD1D.V5.ContinuousProcess.trajectoryLaw_marginal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:27:17.792497+00:00
-- url     : https://prove2.me/theorems/bdbae7a2-d9eb-596e-ab4b-14e10c65aa38
-- title:
--   Continuous Process: trajectory Law marginal
-- statement:
--   Each coordinate of the single path law is the corresponding joint-state law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L544-L550
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L544-L550

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_d2.hex_c9.Thm_FD1D_TrajectoryBridge_trajectoryLaw_marginal

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.trajectoryLaw_marginal
    (a : ℝ) (fallback : Fin m) (t : ℕ) :
    Measure.map (fun path : ℕ → ProcessState m => path t)
        (trajectoryLaw (L := L) a fallback) =
      processLaw (L := L) a fallback t := by sorry
