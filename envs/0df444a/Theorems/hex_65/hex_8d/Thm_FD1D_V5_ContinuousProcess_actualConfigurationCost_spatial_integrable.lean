-- Prove2me | Theorems.hex_65.hex_8d.Thm_FD1D_V5_ContinuousProcess_actualConfigurationCost_spatial_integrable
-- name    : FD1D.V5.ContinuousProcess.actualConfigurationCost_spatial_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T01:21:45.463128+00:00
-- url     : https://prove2.me/theorems/658d5747-95ac-541a-a710-f5664e270b91
-- title:
--   Continuous Process: actual Configuration Cost spatial integrable
-- statement:
--   The configured-cost observable is integrable under every spatial marginal.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L846-L862
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L846-L862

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

theorem FD1D.V5.ContinuousProcess.actualConfigurationCost_spatial_integrable
    (a : ℝ) (hm : 0 < m)
    (fallback : Fin m) (t : ℕ) :
    Integrable
      (fun s : SpatialState m =>
        Dynamics.actualConfigurationCost
          a hm (toConfiguration L s))
      (spatialLaw (L := L) a fallback t) := by sorry
