-- Prove2me | Theorems.hex_cd.hex_e9.Thm_FD1D_V5_ContinuousProcess_processSquaredCost_measurable
-- name    : FD1D.V5.ContinuousProcess.processSquaredCost_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:10:02.810078+00:00
-- url     : https://prove2.me/theorems/cde9818e-a5c9-549a-8fe7-f25b998ef830
-- title:
--   Continuous Process: process Squared Cost measurable
-- statement:
--   The Continuous Process construction uses the process Squared Cost measurable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L670-L677
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L670-L677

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

theorem FD1D.V5.ContinuousProcess.processSquaredCost_measurable
    (L : ℕ) (a : ℝ) (fallback : Fin m) :
    Measurable (processSquaredCost L a fallback) := by sorry
