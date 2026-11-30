-- Prove2me | Theorems.hex_c2.hex_68.Thm_FD1D_V5_ContinuousProcess_spatialKernel_map_count
-- name    : FD1D.V5.ContinuousProcess.spatialKernel_map_count
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:20:31.47839+00:00
-- url     : https://prove2.me/theorems/c2681951-dfcf-5c41-b994-95e2af20d975
-- title:
--   Continuous Process: spatial Kernel map count
-- statement:
--   Mapping every spatial-kernel row through counts gives the finite row.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L329-L341
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/ContinuousProcess.lean#L329-L341

import Definitions.hex_c3.hex_e0.Def_FD1D_V5_ContinuousState
import Definitions.hex_67.hex_63.Def_FD1D_KernelBridge
import Definitions.hex_3b.hex_72.Def_FD1D_V5_Process
import Definitions.hex_a8.hex_63.Def_FD1D_TrajectoryBridge
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.Probability.Kernel.IonescuTulcea.Traj
import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Theorems.hex_e4.hex_1a.Thm_FD1D_V5_spatialCount_measurable

set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory unitInterval
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.spatialKernel_map_count
    (a : ℝ) (ha : 0 < a) (hm : 0 < m)
    (fallback : Fin m) :
    (spatialKernel (L := L) a fallback).map (spatialCount L) =
      (Dynamics.kernel
        (L := L) (m := m) a ha hm).toKernel.comap
          (spatialCount L) (spatialCount_measurable L) := by sorry
