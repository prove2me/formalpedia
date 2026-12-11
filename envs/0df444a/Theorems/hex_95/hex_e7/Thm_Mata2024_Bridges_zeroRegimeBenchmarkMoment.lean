-- Prove2me | Theorems.hex_95.hex_e7.Thm_Mata2024_Bridges_zeroRegimeBenchmarkMoment
-- name    : Mata2024.Bridges.zeroRegimeBenchmarkMoment
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:46:26.166839+00:00
-- url     : https://prove2.me/theorems/95e7fd84-b3e7-5cca-8b77-5062d5fc53e7
-- title:
--   Linear expected raw-path variation envelope for a zero-width leg
-- statement:
--   Linear expected raw-path variation envelope for a zero-width leg. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.zeroRegimeBenchmarkMoment {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) (hBV : BV M) :
    ∃ B : ℝ≥0×(ℝ≥0→ℝ) → ℝ≥0∞, Measurable B ∧
      (∀ T X, IsCadlag X → X 0 = 0 → LocallyBoundedVariationOn X univ →
        ENNReal.ofReal ((variationOnFromTo X univ 0 T-X T)/2) ≤ B (T,X)) ∧
      ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ T : ℝ≥0, (∫⁻ ω, B (T,fun t => M.X t ω) ∂P) ≤ C*(1+(T : ℝ≥0∞)) := by sorry
