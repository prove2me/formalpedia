-- Prove2me | Theorems.hex_66.hex_59.Thm_FD1D_V5_ContinuousProcess_processKernel_comp_product
-- name    : FD1D.V5.ContinuousProcess.processKernel_comp_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:20:30.172622+00:00
-- url     : https://prove2.me/theorems/6659e4e6-a3dd-59b4-9ee7-f6099855e16c
-- title:
--   Continuous Process: process Kernel comp product
-- statement:
--   Starting from an independent state/noise pair preserves that factorization.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L467-L487
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L467-L487

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.processKernel_comp_product
    (a : ℝ) (fallback : Fin m)
    (μ : Measure (SpatialState m)) [SFinite μ] :
    processKernel (L := L) a fallback ∘ₘ (μ.prod noiseLaw) =
      (spatialKernel (L := L) a fallback ∘ₘ μ).prod noiseLaw := by sorry
