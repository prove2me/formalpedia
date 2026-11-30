-- Prove2me | Theorems.hex_95.hex_62.Thm_FD1D_V5_ContinuousProcess_spatialLookup_measurable
-- name    : FD1D.V5.ContinuousProcess.spatialLookup_measurable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:50:56.497401+00:00
-- url     : https://prove2.me/theorems/9562e10b-b37a-5c8b-a550-104853e2f484
-- title:
--   Continuous Process: spatial Lookup measurable
-- statement:
--   Evaluation at a measurably selected finite label is measurable.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L587-L594
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L587-L594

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

theorem FD1D.V5.ContinuousProcess.spatialLookup_measurable :
    Measurable (fun p : SpatialState m × Fin m => p.1 p.2) := by sorry
