-- Prove2me | Theorems.hex_97.hex_b7.Thm_Loeffen2008_Bridges_scaleDerivativePositiveAndDivergent
-- name    : Loeffen2008.Bridges.scaleDerivativePositiveAndDivergent
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:22:50.134827+00:00
-- url     : https://prove2.me/theorems/97b75b0b-6534-5797-af59-e20850fc4418
-- title:
--   The positive scale derivative grows without bound
-- statement:
--   For a differentiable q-scale curve, the corrected strict two-sided exit identity bounds its slope below by the positive Esscher rate times its value, yielding positive slope and divergence of the slope.
-- source:
--   Loeffen (2008), Lemma 5; https://arxiv.org/abs/0811.1862

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Bridges.scaleDerivativePositiveAndDivergent {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    (∀ x > 0, 0 < deriv W x) ∧ Tendsto (deriv W) atTop atTop ∧
      ∃ φ : ℝ, 0 < φ ∧ ∀ x > 0, φ * W x ≤ deriv W x := by sorry
