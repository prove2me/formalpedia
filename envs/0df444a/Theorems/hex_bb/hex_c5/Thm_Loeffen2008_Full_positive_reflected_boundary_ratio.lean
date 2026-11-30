-- Prove2me | Theorems.hex_bb.hex_c5.Thm_Loeffen2008_Full_positive_reflected_boundary_ratio
-- name    : Loeffen2008.Full.positive_reflected_boundary_ratio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:32:56.99979+00:00
-- url     : https://prove2.me/theorems/bbc586f9-2340-557a-8927-5a41d3af64ea
-- title:
--   Positive reflected boundary reward and strictly positive slope
-- statement:
--   For a positive barrier, the genuine discounted running-supremum reward until drawdown ruin equals the scale ratio at the barrier, and the positive-discount scale slope is strictly positive.
-- source:
--   Loeffen (2008), Proposition 1; https://arxiv.org/pdf/0811.1862

import Definitions.hex_9d.hex_9c.Def_AvramDividend_Classical_ReflectionBarrier
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Full.positive_reflected_boundary_ratio
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : ¬ X.HasMonotonePaths)
    [𝓕.IsRightContinuous]
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hreg : ContDiffOn ℝ 1 W (Ioi 0)) :
    ∀ a : ℝ, 0 < a →
      0 < deriv W a ∧ barrierSupValue X a q = ENNReal.ofReal (W a / deriv W a) := by sorry
