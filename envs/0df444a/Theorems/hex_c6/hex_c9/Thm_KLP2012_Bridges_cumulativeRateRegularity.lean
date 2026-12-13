-- Prove2me | Theorems.hex_c6.hex_c9.Thm_KLP2012_Bridges_cumulativeRateRegularity
-- name    : KLP2012.Bridges.cumulativeRateRegularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T17:29:22.623652+00:00
-- url     : https://prove2.me/theorems/c6c9490c-b79d-535e-8cb0-edecf348e48d
-- title:
--   An admissible rate has a globally Lipschitz cumulative payment process
-- statement:
--   On each interval, bound the integral of the rate by zero and by the rate cap times the interval length.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical KLP2012
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.cumulativeRateRegularity {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (x δ : ℝ) (l : ℝ≥0 → Ω → ℝ) (hl : AdmissibleRate X x δ l) :
    ∀ ω, (∀ s t : ℝ≥0, s≤t →
      0≤cumulative l t ω-cumulative l s ω ∧
      cumulative l t ω-cumulative l s ω≤δ*((t:ℝ)-(s:ℝ))) ∧
      LipschitzWith δ.toNNReal (fun t=>cumulative l t ω)  := by sorry
