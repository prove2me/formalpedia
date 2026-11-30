-- Prove2me | Theorems.hex_70.hex_b6.Thm_FD1D_V5_ContinuousProcess_trajectoryLawFrom_marginal
-- name    : FD1D.V5.ContinuousProcess.trajectoryLawFrom_marginal
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:33:40.327552+00:00
-- url     : https://prove2.me/theorems/70b63514-3141-58ab-b72a-b1a0469591b8
-- title:
--   Continuous Process: trajectory Law From marginal
-- statement:
--   Each trajectory coordinate has the recursively iterated joint-state law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L161-L168
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L161-L168

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.trajectoryLawFrom_marginal
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀]
    (a : ℝ) (fallback : Fin m) (t : ℕ) :
    Measure.map (fun path : ℕ → ProcessState m => path t)
        (trajectoryLawFrom (L := L) μ₀ a fallback) =
      processLawFrom (L := L) μ₀ a fallback t := by sorry
