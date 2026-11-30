-- Prove2me | Theorems.hex_b2.hex_b4.Thm_FD1D_V5_ContinuousProcess_actualConfigurationSquaredCost_spatialLawFrom_integrable
-- name    : FD1D.V5.ContinuousProcess.actualConfigurationSquaredCost_spatialLawFrom_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:57:11.164781+00:00
-- url     : https://prove2.me/theorems/b2b48bcf-cfef-56b7-8da5-45d3b353a404
-- title:
--   Continuous Process: actual Configuration Squared Cost spatial Law From integrable
-- statement:
--   The configured-cost observable is integrable under each generalized spatial law.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L208-L225
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L208-L225

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.actualConfigurationSquaredCost_spatialLawFrom_integrable
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀]
    (a : ℝ) (hm : 0 < m) (fallback : Fin m) (t : ℕ) :
    Integrable
      (fun s : SpatialState m =>
        Dynamics.actualConfigurationSquaredCost
          a hm (toConfiguration L s))
      (spatialLawFrom (L := L) μ₀ a fallback t) := by sorry
