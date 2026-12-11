-- Prove2me | Theorems.hex_b1.hex_7f.Thm_Mata2024_Bridges_linearRationalLevyEnvelope
-- name    : Mata2024.Bridges.linearRationalLevyEnvelope
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T19:44:07.99747+00:00
-- url     : https://prove2.me/theorems/b17f1862-4b7b-5915-83b0-0acc7f5c1c38
-- title:
--   Linear mean bound for Lévy segment excursions
-- statement:
--   Finite unit moment and stationary increments imply a linear expected envelope, without assuming the driver is nonmonotone.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Mata2024.Bridges.linearRationalLevyEnvelope {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (hM : Integrable (M.X 1) P) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ T : ℝ≥0,
      (∫⁻ ω, ∑ j ∈ Finset.range (⌊(T : ℝ)⌋₊+1), ⨆ r : ℚ, ENNReal.ofReal
        (|M.X ((j : ℝ≥0)+min 1 (Real.toNNReal (r : ℝ))) ω-M.X j ω|) ∂P)
        ≤ C*(1+(T : ℝ≥0∞)) := by sorry
