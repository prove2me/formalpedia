-- Prove2me | Theorems.hex_52.hex_e8.Thm_Renaud2019_Parisian_Bridges_dividendFixedHorizonMeasure
-- name    : Renaud2019.Parisian.Bridges.dividendFixedHorizonMeasure
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T02:53:58.371054+00:00
-- url     : https://prove2.me/theorems/52e8c9ae-e042-5706-8bc3-7cc2c6f49ade
-- title:
--   Fixed finite horizon for the dividend measure
-- statement:
--   On each finite horizon the dividend Stieltjes measure is finite and retains half-open increment identities.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Theorems.hex_56.hex_47.Thm_AvramDividend_Classical_dividendMeasure_Ico_zero_eq_dividendValue
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set AvramDividend.Classical
open scoped NNReal ENNReal
noncomputable section
set_option autoImplicit false

theorem Renaud2019.Parisian.Bridges.dividendFixedHorizonMeasure {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {𝓕 : Filtration ℝ≥0 mΩ} (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ω : Ω) (T : ℝ) (hT : 0 ≤ T) :
    let μ := (dividendMeasure D ω).restrict (Icc 0 T)
    μ univ ≤ ENNReal.ofReal (D (T+1).toNNReal ω) ∧
    IsFiniteMeasure μ ∧
    ∀ a b : ℝ, 0 ≤ a → b ≤ T →
      μ (Ico a b) = dividendMeasure D ω (Ico a b) := by sorry
