-- Prove2me | Theorems.hex_73.hex_e6.Thm_FD1D_V5_ContinuousProcess_integral_processSquaredCost_processLawFrom
-- name    : FD1D.V5.ContinuousProcess.integral_processSquaredCost_processLawFrom
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T00:59:08.259821+00:00
-- url     : https://prove2.me/theorems/73e68754-39ee-51cf-ab5b-3221bc45a80a
-- title:
--   Continuous Process: integral process Squared Cost process Law From
-- statement:
--   Joint-state expected cost equals the generalized spatial configured-cost integral.
--
--   Source: https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L228-L250
-- source:
--   https://github.com/ykanoria/FD1d-Lean/blob/26a5b4e2fd83fa86053239e09e92af370c62f18c/FD1D/V5/InitialProcess.lean#L228-L250

import Definitions.hex_f6.hex_6b.Def_FD1D_V5_ContinuousProcess
import Definitions.hex_37.hex_68.Def_FD1D_V5_InitialProcess
set_option autoImplicit true
open FD1D
noncomputable section
open Set MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
open FD1D.V5 FD1D.V5.ContinuousProcess
variable {L m : ℕ}

theorem FD1D.V5.ContinuousProcess.integral_processSquaredCost_processLawFrom
    (μ₀ : Measure (SpatialState m)) [IsProbabilityMeasure μ₀]
    (a : ℝ) (hm : 0 < m) (fallback : Fin m) (t : ℕ) :
    (∫ z : ProcessState m,
        processSquaredCost L a (SupplyConfiguration.canonicalFallback hm) z
          ∂processLawFrom (L := L) μ₀ a fallback t) =
      ∫ s : SpatialState m,
        Dynamics.actualConfigurationSquaredCost
          a hm (toConfiguration L s)
          ∂spatialLawFrom (L := L) μ₀ a fallback t := by sorry
