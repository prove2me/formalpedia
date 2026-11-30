-- Prove2me | Theorems.hex_a2.hex_07.Thm_FD1D_V5_ContinuousProcess_integral_processCost_noise_eq_actualConfigurationCost
-- name    : FD1D.V5.ContinuousProcess.integral_processCost_noise_eq_actualConfigurationCost
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:21:27.962663+00:00
-- url     : https://prove2.me/theorems/a2075133-6b23-51b6-ad70-d67a459a29f2
-- title:
--   Continuous Process: integral process Cost noise eq actual Configuration Cost
-- statement:
--   With the canonical fallback, the conditional reward is `actualConfigurationCost`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L762-L771
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L762-L771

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

theorem FD1D.V5.ContinuousProcess.integral_processCost_noise_eq_actualConfigurationCost
    (L : ℕ) (a : ℝ) (hm : 0 < m) (s : SpatialState m) :
    (∫ z : Noise,
        processCost L a (SupplyConfiguration.canonicalFallback hm)
          (s, z) ∂noiseLaw) =
      Dynamics.actualConfigurationCost
        a hm (toConfiguration L s) := by sorry
