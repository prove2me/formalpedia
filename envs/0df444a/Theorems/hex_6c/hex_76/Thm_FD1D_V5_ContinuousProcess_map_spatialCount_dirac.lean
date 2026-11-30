-- Prove2me | Theorems.hex_6c.hex_76.Thm_FD1D_V5_ContinuousProcess_map_spatialCount_dirac
-- name    : FD1D.V5.ContinuousProcess.map_spatialCount_dirac
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:38:11.44771+00:00
-- url     : https://prove2.me/theorems/6c76bfb1-3d3a-47b1-a5aa-88b827424f61
-- title:
--   Continuous Process: map spatial Count dirac
-- statement:
--   The count pushforward of a fixed spatial state is its finite point law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L341-L345
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L341-L345

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.map_spatialCount_dirac (L : ℕ) (s₀ : SpatialState m) :
    Measure.map (spatialCount L) (Measure.dirac s₀) =
      (FiniteLaw.dirac (spatialCount L s₀)).toMeasure := by sorry
