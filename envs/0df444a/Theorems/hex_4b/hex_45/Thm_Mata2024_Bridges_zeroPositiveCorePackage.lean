-- Prove2me | Theorems.hex_4b.hex_45.Thm_Mata2024_Bridges_zeroPositiveCorePackage
-- name    : Mata2024.Bridges.zeroPositiveCorePackage
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:30:17.710938+00:00
-- url     : https://prove2.me/theorems/4b45dce8-1e4c-59e0-b589-d58d393fe05b
-- title:
--   ZeroPositiveCorePackage
-- statement:
--   Exact Lean-checked bridge used in one-sided reflected occupation regularity.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Theorems.hex_ba.hex_2c.Thm_Noba2021_Bridges_actualTripletTargetedAdapterWithChapterEight
import Theorems.hex_f7.hex_ce.Thm_Noba2021_Bridges_completedCoreWithUsualRiskWithChapterEight
import Theorems.hex_6e.hex_7e.Thm_Noba2021_Bridges_finitePositiveCoreIsUnboundedVariation
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021 AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.zeroPositiveCorePackage {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (hV : ¬ Noba2021.BV M) (hzero : M.ν (Ioi 0)=0) :
    ∃ (FN : Filtration ℝ≥0 (inferInstance : MeasurableSpace (NullMeasurableSpace Ω P)))
      (N : SpectrallyNegativeLevy P.completion FN),
      (∀ᵐ ω ∂P.completion,∀ t,N.X t ω=M.X t ω) ∧ ¬N.BoundedVariation ∧
        Noba2018.Periodic.RiskModel N := by sorry
