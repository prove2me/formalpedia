-- Prove2me | Theorems.hex_4a.hex_73.Thm_FD1D_V5_ContinuousProcess_map_noiseLeaves_eq_leafPairLaw
-- name    : FD1D.V5.ContinuousProcess.map_noiseLeaves_eq_leafPairLaw
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:27:44.416391+00:00
-- url     : https://prove2.me/theorems/4a73e10e-eb01-566c-86ff-49aa19348b93
-- title:
--   Continuous Process: map noise Leaves eq leaf Pair Law
-- statement:
--   The continuous noise pair, mapped to deleted/arrived leaves, has `leafPairLaw`.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L237-L250
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L237-L250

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

theorem FD1D.V5.ContinuousProcess.map_noiseLeaves_eq_leafPairLaw
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (s : SpatialState m) :
    Measure.map
        (fun z : Noise =>
          ((Dynamics.stateDyadicMass a (spatialCount L s)).selectedIndex
              (z.1 : ℝ),
            DyadicMass.uniformArrivalLeaf L (z.2 : ℝ)))
        noiseLaw =
      (leafPairLaw (L := L) a ha hm s).toMeasure := by sorry
