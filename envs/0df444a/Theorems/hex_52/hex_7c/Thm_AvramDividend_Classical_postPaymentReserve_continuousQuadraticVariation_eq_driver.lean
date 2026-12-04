-- Prove2me | Theorems.hex_52.hex_7c.Thm_AvramDividend_Classical_postPaymentReserve_continuousQuadraticVariation_eq_driver
-- name    : AvramDividend.Classical.postPaymentReserve_continuousQuadraticVariation_eq_driver
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T16:42:21.492114+00:00
-- url     : https://prove2.me/theorems/527ca01c-050c-5c34-94b7-80686678ebd4
-- title:
--   Original post-payment reserve has the same continuous quadratic variation as its Lévy driver
-- statement:
--   The original right-limit dividend path is an adapted cadlag finite-variation process, hence a semimartingale in the usual right-continuation filtration. Adding it back to the controlled reserve does not change the continuous bracket, by the proved finite-variation perturbation theorem. Adding the constant initial capital to the original driver likewise does not change the bracket. The resulting processes coincide pathwise, so indistinguishability of their continuous brackets gives the asserted identity on a common full-measure event. This does not assume continuous dividends or finite jump activity.
-- source:
--   Avram, Palmowski and Pistorius (2007), Proposition 4(i); finite variation bracket invariance 1e0bcc3b-048a-55b4-b213-a0c8d19e0cb7.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_68.hex_da.Def_StochLean_Probability_Process_Semimartingale_QuadraticCovariation_ContinuousPart_F000
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical

theorem AvramDividend.Classical.postPaymentReserve_continuousQuadraticVariation_eq_driver
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {F : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P F) (x : ℝ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy F D)
    (hF : F.rightCont.IsUsual P)
    (hX : IsSemimartingale X.X F.rightCont P)
    (hU : IsSemimartingale (fun t ω => x + X.X t ω - rightLimit D t ω)
      F.rightCont P) :
    Indistinguishable (hU.continuousQuadraticVariation hF)
      (hX.continuousQuadraticVariation hF) P := by sorry
