-- Prove2me | Theorems.hex_84.hex_84.Thm_FD1D_V5_ContinuousProcess_integral_processSquaredCost_noise
-- name    : FD1D.V5.ContinuousProcess.integral_processSquaredCost_noise
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:55:42.595138+00:00
-- url     : https://prove2.me/theorems/8484449a-a349-5366-9a5a-ec5fd809d41f
-- title:
--   Continuous Process: integral process Squared Cost noise
-- statement:
--   Integrating the squared cost over current noise gives the configured
--   conditional second moment.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L775-L830
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L775-L830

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

theorem FD1D.V5.ContinuousProcess.integral_processSquaredCost_noise
    (L : ℕ) (a : ℝ) (fallback : Fin m) (s : SpatialState m) :
    ∫ z : Noise, processSquaredCost L a fallback (s, z) ∂noiseLaw =
      Transport.expectedActualSquaredDistance
        (toConfiguration L s)
        (Dynamics.stateDyadicMass a (spatialCount L s))
        fallback := by sorry
