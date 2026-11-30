-- Prove2me | Theorems.hex_6c.hex_28.Thm_FD1D_V5_ContinuousProcess_map_noiseLeaves
-- name    : FD1D.V5.ContinuousProcess.map_noiseLeaves
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:23:15.514876+00:00
-- url     : https://prove2.me/theorems/6c28d667-6319-5e2d-a649-4c1feebc2045
-- title:
--   Continuous Process: map noise Leaves
-- statement:
--   The two leaf labels extracted from one noise pair have the product law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L93-L108
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L93-L108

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

theorem FD1D.V5.ContinuousProcess.map_noiseLeaves
    (q : DyadicMass L) (hq : q.IsProbability) :
    Measure.map
        (fun z : Noise =>
          (q.selectedIndex (z.1 : ℝ),
            DyadicMass.uniformArrivalLeaf L (z.2 : ℝ)))
        noiseLaw =
      ((q.selectedIndexLaw hq).product
        (FiniteLaw.uniform : FiniteLaw (DyadicNode L))).toMeasure := by sorry
