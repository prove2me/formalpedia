-- Prove2me | Theorems.hex_aa.hex_63.Thm_FD1D_V5_ContinuousProcess_processSquaredCost_integrable
-- name    : FD1D.V5.ContinuousProcess.processSquaredCost_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:14:15.454261+00:00
-- url     : https://prove2.me/theorems/aa63c240-511f-4ba3-86f9-8935d925c7c0
-- title:
--   Continuous Process: process Squared Cost integrable
-- statement:
--   The squared process cost is integrable under every finite measure.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L693-L702
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L693-L702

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

theorem FD1D.V5.ContinuousProcess.processSquaredCost_integrable
    (L : ℕ) (a : ℝ) (fallback : Fin m)
    (μ : Measure (ProcessState m)) [IsFiniteMeasure μ] :
    Integrable (processSquaredCost L a fallback) μ := by sorry
