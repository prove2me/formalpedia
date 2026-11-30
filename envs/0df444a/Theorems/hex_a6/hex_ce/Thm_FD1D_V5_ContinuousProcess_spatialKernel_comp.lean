-- Prove2me | Theorems.hex_a6.hex_ce.Thm_FD1D_V5_ContinuousProcess_spatialKernel_comp
-- name    : FD1D.V5.ContinuousProcess.spatialKernel_comp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:40:45.033838+00:00
-- url     : https://prove2.me/theorems/a6ceb6ac-4468-5814-a6cc-f52b3df5bd87
-- title:
--   Continuous Process: spatial Kernel comp
-- statement:
--   Spatial-kernel composition is the pushforward of state/noise product law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L451-L464
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L451-L464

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

theorem FD1D.V5.ContinuousProcess.spatialKernel_comp
    (a : ℝ) (fallback : Fin m)
    (μ : Measure (SpatialState m)) [SFinite μ] :
    spatialKernel (L := L) a fallback ∘ₘ μ =
      Measure.map
        (fun p : SpatialState m × Noise =>
          spatialStep L a fallback p.1 p.2)
        (μ.prod noiseLaw) := by sorry
