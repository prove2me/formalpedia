-- Prove2me | Theorems.hex_86.hex_5d.Thm_Kyprianou_Ch08_StageB_gaussianScaleHasRightSecantAllDiscountsV1
-- name    : Kyprianou.Ch08.StageB.gaussianScaleHasRightSecantAllDiscountsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T10:51:56.063566+00:00
-- url     : https://prove2.me/theorems/865d917f-2cd0-5bab-95a9-6c6598c3f290
-- title:
--   Gaussian scale has its origin right slope at every nonnegative discount
-- statement:
--   For a spectrally negative Lévy process in the Avram model with positive Gaussian coefficient, a family of scale functions has origin right secant limit two divided by the Gaussian coefficient squared at every nonnegative discount, without the Avram Standing assumptions.
-- source:
--   Kyprianou, Introductory Lectures on Fluctuations of Lévy Processes with Applications (2006), Chapter 8, Exercise 8.5(ii) (supporting lemma).

import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_c1.hex_b8.Thm_AvramDividend_Classical_chat04_scale_zero_origin_of_unbounded_variation
import Theorems.hex_7b.hex_9f.Thm_AvramDividend_Classical_unbounded_scale_zero_origin_zero_discount
import Theorems.hex_f8.hex_d6.Thm_AvramDividend_Classical_unbounded_scale_discount_secant_convolution
import Theorems.hex_b3.hex_b0.Thm_AvramDividend_Classical_avram_wave4_01_unbounded_variation_C1_without_standing
import Theorems.hex_62.hex_49.Thm_AvramDividend_Classical_scaleFunction_derivRightLimit_at_zero_eq_two_over_sigma
import Theorems.hex_7b.hex_88.Thm_Kyprianou_Ch08_StageB_extendedRightSecantOfDerivativeLimitV1
import Theorems.hex_12.hex_28.Thm_Kyprianou_Ch08_StageB_zeroDiscountRightSecantFromVolterraV1

open MeasureTheory Filter Set Topology AvramDividend.Classical
open scoped NNReal ENNReal

/-- The Gaussian scale slope in secant form, without the Avram Standing hypothesis. -/

theorem Kyprianou.Ch08.StageB.gaussianScaleHasRightSecantAllDiscountsV1 {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ}
    (A : SpectrallyNegativeLevy P F) (hσ : 0 < A.σ)
    (W : ℝ → ℝ → ℝ)
    (hW : ∀ q : ℝ, 0 ≤ q → IsScaleFunction A q (W q))
    (q : ℝ) (hq : 0 ≤ q) :
    Tendsto (fun x : ℝ => (((W q x - W q 0) / x : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (((2 / A.σ ^ 2 : ℝ) : EReal))) := by sorry
