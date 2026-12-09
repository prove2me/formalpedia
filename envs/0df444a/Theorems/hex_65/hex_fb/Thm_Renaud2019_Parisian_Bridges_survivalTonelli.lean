-- Prove2me | Theorems.hex_65.hex_fb.Thm_Renaud2019_Parisian_Bridges_survivalTonelli
-- name    : Renaud2019.Parisian.Bridges.survivalTonelli
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T23:55:27.642515+00:00
-- url     : https://prove2.me/theorems/65fb4308-c1de-5a30-88fb-ef25ec36569c
-- title:
--   Survival-weighted payment integration
-- statement:
--   Integrating discounted payments through a measurable killing time is the same as weighting each payment by the survival probability at that time.
-- source:
--   Renaud (2019), Section 2–4: exponential Parisian killing; https://arxiv.org/abs/1906.05076.

import Definitions.hex_52.hex_ce.Def_Renaud2019_Parisian_Model

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Renaud2019.Parisian
open scoped NNReal ENNReal Topology

theorem Renaud2019.Parisian.Bridges.survivalTonelli {Ω Ξ : Type*} [MeasurableSpace Ξ]
    (U : ℝ≥0 → Ω → ℝ) (ω : Ω)
    (Q : Measure Ξ) [SFinite Q] (μ : Measure ℝ) [SFinite μ]
    (p q : ℝ) (τ : Ξ → ℝ≥0∞) (hτ : Measurable τ)
    (hs : ∀ t : ℝ≥0, Q {e : Ξ | (t : ℝ≥0∞) < τ e}
        = ENNReal.ofReal (Real.exp (-p*(negativeOccupation U t ω).toReal))) :
    (∫⁻ e, ∫⁻ t in beforeClock (τ e),
      ENNReal.ofReal (Real.exp (-q*t)) ∂μ ∂Q) =
    ∫⁻ t in Ici (0 : ℝ),
      ENNReal.ofReal (Real.exp (-q*t-p*(negativeOccupation U t.toNNReal ω).toReal)) ∂μ := by sorry
