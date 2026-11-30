-- Prove2me | Theorems.hex_c1.hex_5c.Thm_FD1D_V5_ContinuousProcess_trajectoryExpectedCost_eq_spatial
-- name    : FD1D.V5.ContinuousProcess.trajectoryExpectedCost_eq_spatial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:24:30.954819+00:00
-- url     : https://prove2.me/theorems/c15c48a3-4eb9-5100-a160-1d7b7d078fb1
-- title:
--   Continuous Process: trajectory Expected Cost eq spatial
-- statement:
--   The path-coordinate reward is the corresponding spatial marginal cost.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L895-L924
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L895-L924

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

theorem FD1D.V5.ContinuousProcess.trajectoryExpectedCost_eq_spatial
    (a : ℝ) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    trajectoryExpectedCost (L := L) a hm fallback t =
      ∫ s : SpatialState m,
        Dynamics.actualConfigurationCost
          a hm (toConfiguration L s)
          ∂spatialLaw (L := L) a fallback t := by sorry
