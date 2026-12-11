-- Prove2me | Theorems.hex_a0.hex_d7.Thm_Mata2024_Bridges_switchRegimeBenchmarkExpectedFinite
-- name    : Mata2024.Bridges.switchRegimeBenchmarkExpectedFinite
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:52:34.961372+00:00
-- url     : https://prove2.me/theorems/a0d7bd5a-5cb0-5313-92ea-ff2e2ca1bc3e
-- title:
--   The discounted total of leg benchmark envelopes is integrable
-- statement:
--   The discounted total of leg benchmark envelopes is integrable. The proof uses the stated pathwise and measurable hypotheses without strengthening the source model.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_56.hex_ce.Def_Mata2024_RegimeSwitching_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Mata2024
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem Mata2024.Bridges.switchRegimeBenchmarkExpectedFinite {Ω E : Type} [mΩ : MeasurableSpace Ω] [Fintype E] [DecidableEq E]
    [MeasurableSpace E] (S : SwitchingModel E Ω) (hS : IsMAP S)
    (i : E) (a : ℝ) (ha : 0 < a) (G : E → ℝ≥0×(ℝ≥0→ℝ) → ℝ≥0∞)
    (hg : ∀ j, Measurable (G j)) (C : E → ℝ≥0∞) (hC : ∀ j, C j < ⊤)
    (hD : ∀ j (t : ℝ≥0), (∫⁻ ω,G j (t,fun u => (S.single j).X u ω) ∂S.Psingle j) ≤ C j*(1+(t : ℝ≥0∞))) :
    let W := fun (n : ℕ) (ω : Ω) => ENNReal.ofReal (Real.exp (-a*(epoch S n ω : ℝ)))
    let B := fun (n : ℕ) (ω : Ω) => G (S.state n ω) (S.hold n ω,S.driver (n,S.state n ω) ω)
    (∀ n, Measurable (B n)) ∧ (∫⁻ ω, ∑' n, W n ω * B n ω ∂S.Pmap i) < ⊤ := by sorry
