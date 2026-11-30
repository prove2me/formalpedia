-- Prove2me | Theorems.hex_a8.hex_d8.Thm_Loeffen2008_Full_zero_barrier_bounded_variation
-- name    : Loeffen2008.Full.zero_barrier_bounded_variation
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:32:56.684972+00:00
-- url     : https://prove2.me/theorems/a8d8d520-bc73-5513-a8ae-aca8ebdd11fc
-- title:
--   Zero-barrier boundary under bounded variation
-- statement:
--   For bounded variation, the zero barrier dividend value equals the nonnegative scale boundary ratio; in finite activity it is drift divided by discount plus jump rate, and in infinite activity it vanishes.
-- source:
--   Loeffen (2008), Proposition 1; https://arxiv.org/pdf/0811.1862

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.zero_barrier_bounded_variation
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) (hBV : X.BoundedVariation) :
    0 ≤ barrierValue W 0 0 ∧
      dividendValue X q 0 (barrierStrategy X 0 0) = ENNReal.ofReal (barrierValue W 0 0) := by sorry
