-- Prove2me | Theorems.hex_a0.hex_68.Thm_FD1D_V5_ContinuousProcess_processLawFrom_eq_product
-- name    : FD1D.V5.ContinuousProcess.processLawFrom_eq_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:31:06.861345+00:00
-- url     : https://prove2.me/theorems/a068c446-f9b0-59f2-9484-0f6d7bf271ce
-- title:
--   Continuous Process: process Law From eq product
-- statement:
--   Current noise stays independent of the live inventory for every `μ₀`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L128-L142
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L128-L142

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.processLawFrom_eq_product
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀]
    (a : ℝ) (fallback : Fin m) (t : ℕ) :
    processLawFrom (L := L) μ₀ a fallback t =
      (spatialLawFrom (L := L) μ₀ a fallback t).prod noiseLaw := by sorry
