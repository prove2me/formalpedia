-- Prove2me | Theorems.hex_bd.hex_2b.Thm_FD1D_V5_ContinuousProcess_map_uniformArrivalLeaf_volume
-- name    : FD1D.V5.ContinuousProcess.map_uniformArrivalLeaf_volume
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:14:54.425133+00:00
-- url     : https://prove2.me/theorems/bd2bad0a-469d-54f0-94b2-94c3fa14b5c3
-- title:
--   Continuous Process: map uniform Arrival Leaf volume
-- statement:
--   The replenishment coordinate induces the uniform dyadic-leaf law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L74-L90
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L74-L90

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

theorem FD1D.V5.ContinuousProcess.map_uniformArrivalLeaf_volume (L : ℕ) :
    Measure.map
        (fun u : unitInterval =>
          DyadicMass.uniformArrivalLeaf L (u : ℝ)) volume =
      (FiniteLaw.uniform : FiniteLaw (DyadicNode L)).toMeasure := by sorry
