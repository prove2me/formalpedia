-- Prove2me | Theorems.hex_60.hex_fb.Thm_Loeffen2008_Full_general_positive_exit_ratio
-- name    : Loeffen2008.Full.general_positive_exit_ratio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:32:56.685744+00:00
-- url     : https://prove2.me/theorems/60fbac5b-f623-544e-842c-3eb63c9767cd
-- title:
--   General positive-barrier two-sided exit and scale positivity
-- statement:
--   Under Loeffen's hypotheses the positive-barrier scale function is strictly positive and the killed two-sided exit discount is the scale ratio.
-- source:
--   Loeffen (2008), Proposition 1; https://arxiv.org/pdf/0811.1862

import Definitions.hex_a1.hex_51.Def_AvramDividend_Classical_TwoSidedExit
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.general_positive_exit_ratio
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ a x : ℝ, 0 < a → 0 ≤ x → x ≤ a →
      0 < W a ∧ twoSidedExitExpectation X q a x = ENNReal.ofReal (W x / W a) := by sorry
