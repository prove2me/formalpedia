-- Prove2me | Theorems.hex_53.hex_ce.Thm_Kyprianou_Ch08_StageB_source_normalized_descending_factor_of_calendar_drawdown_ratio
-- name    : Kyprianou.Ch08.StageB.source_normalized_descending_factor_of_calendar_drawdown_ratio
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:08:18.767251+00:00
-- url     : https://prove2.me/theorems/53ce4712-38b1-53ec-81e4-74302c42cfa0
-- title:
--   Actual terminal-drawdown ratios determine the normalized zero-calendar descending factor
-- statement:
--   For a spectrally negative source with the positive-calendar terminal-drawdown ratios, the height exponent at zero calendar rate is a positive constant times ψ(β)/(β−Φ(0)) for β>Φ(0). The real-strip formula near the origin suffices.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_2f.hex_b4.Thm_AvramDividend_Classical_avram_ws01e_bt_new_original_clock_descending_real_finite_strip
import Theorems.hex_fc.hex_8b.Thm_AvramDividend_Classical_avram_ws01e_bt_new_levy_psi_analytic_on_positive
import Theorems.hex_50.hex_07.Thm_Kyprianou_Ch08_StageB_descending_factor_normalization_from_real_calendar_strips
import Theorems.hex_eb.hex_4f.Thm_Kyprianou_Ch08_StageB_phi_tendsto_zero_from_scale_domain
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB AvramDividend.Classical

/-- An actual exponential-clock factor ratio for the terminal drawdown
determines a proportional zero-calendar-rate descending factor.
Only the real positive strip of the drawdown law is needed. -/

theorem Kyprianou.Ch08.StageB.source_normalized_descending_factor_of_calendar_drawdown_ratio {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 mΩ} (A : SpectrallyNegativeLevy P F)
    (ψ : ℝ → ℝ) (hψ : ∀ s : ℝ, 0 ≤ s → A.ψ s = ψ s)
    (hD : ∀ p : ℝ, 0 ≤ p → IsScaleTransformDomainBridge ψ p)
    (k : ℂ → ℂ → ℂ)
    (hHol : ∀ p : ℝ, 0 < p → DifferentiableOn ℂ (k (p : ℂ)) {z | 0 < z.re})
    (h0 : ∀ β : ℝ, 0 < β →
      Tendsto (fun p : ℝ => (k (p : ℂ) (β : ℂ)).re) (𝓝[>] (0 : ℝ)) (𝓝 ((k 0 (β : ℂ)).re)))
    (hPos : ∀ β : ℝ, Phi ψ 0 < β → 0 < (k 0 (β : ℂ)).re)
    (hRatio : ∀ p : ℝ, 0 < p → ∀ β : ℝ, 0 < β → β < Phi ψ p →
      (mgf (fun z : Ω × ℝ => -(AvramDividend.Classical.runningSup A (Real.toNNReal z.2) z.1 -
        A.X (Real.toNNReal z.2) z.1)) (P.prod (expMeasure p)) β) *
        (k (p : ℂ) (β : ℂ)).re = (k (p : ℂ) 0).re) :
    ∃ c : ℝ, 0 < c ∧ ∀ β : ℝ, Phi ψ 0 < β →
      (k 0 (β : ℂ)).re = c * (ψ β / (β - Phi ψ 0)) := by sorry
