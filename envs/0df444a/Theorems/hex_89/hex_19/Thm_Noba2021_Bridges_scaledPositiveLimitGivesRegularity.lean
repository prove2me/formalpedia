-- Prove2me | Theorems.hex_89.hex_19.Thm_Noba2021_Bridges_scaledPositiveLimitGivesRegularity
-- name    : Noba2021.Bridges.scaledPositiveLimitGivesRegularity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:21:51.054525+00:00
-- url     : https://prove2.me/theorems/89191f95-e8c6-539b-9ace-2f6584eb43d3
-- title:
--   Positive small-time scaled weak limit implies immediate upward passage
-- statement:
--   Portmanteau gives positive increments at arbitrarily small times in probability; every fixed positive horizon then contains an upward passage almost surely.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.scaledPositiveLimitGivesRegularity {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : Measurable τ) (hτX : τ=firstAbove X 0)
    (t : ℕ → ℝ≥0) (ht : ∀ n, 0<t n) (ht₀ : Tendsto t atTop (𝓝 0))
    (μ : ℕ → ProbabilityMeasure ℝ)
    (hμ : ∀ n, (μ n : Measure ℝ)=P.map (fun ω => X (t n) ω/(t n:ℝ)))
    (hXm : ∀ n, Measurable (X (t n))) (b : ℝ) (hb : 0<b)
    (hWeak : Tendsto μ atTop (𝓝 (⟨Measure.dirac b,inferInstance⟩ : ProbabilityMeasure ℝ))) :
    ∀ᵐ ω ∂P, τ ω=0 := by sorry
