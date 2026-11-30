-- Prove2me | Theorems.hex_c7.hex_80.Thm_FD1D_V5_ContinuousProcess_trajectoryExpectedSquaredCostFrom_eq_spatial
-- name    : FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCostFrom_eq_spatial
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:33:53.906131+00:00
-- url     : https://prove2.me/theorems/c780936a-4c6d-5a46-82ba-22bd96ae71c6
-- title:
--   Continuous Process: trajectory Expected Squared Cost From eq spatial
-- statement:
--   Generalized trajectory cost equals the spatial configured-cost integral.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L261-L290
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L261-L290

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.trajectoryExpectedSquaredCostFrom_eq_spatial
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀]
    (a : ℝ) (hm : 0 < m) (fallback : Fin m) (t : ℕ) :
    trajectoryExpectedSquaredCostFrom (L := L) μ₀ a hm fallback t =
      ∫ s : SpatialState m,
        Dynamics.actualConfigurationSquaredCost
          a hm (toConfiguration L s)
          ∂spatialLawFrom (L := L) μ₀ a fallback t := by sorry
