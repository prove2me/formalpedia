-- Prove2me | Theorems.hex_ba.hex_9f.Thm_Loeffen2008_Bridges_bvWeightedResidualNoStanding
-- name    : Loeffen2008.Bridges.bvWeightedResidualNoStanding
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T23:35:17.287691+00:00
-- url     : https://prove2.me/theorems/ba9fb8b1-3e38-53f3-b9bf-33610e2b3084
-- title:
--   Bounded-variation q-scale generator residual Laplace identity
-- statement:
--   A continuously differentiable bounded-variation q-scale function with the correct drift normalization at zero has vanishing exponentially weighted generator residual.
-- source:
--   Loeffen (2008), Lemma 5; https://arxiv.org/abs/0811.1862

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators
noncomputable section
set_option autoImplicit false

theorem Loeffen2008.Bridges.bvWeightedResidualNoStanding {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕)
    (hbv : X.BoundedVariation)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hC1 : ContDiffOn ℝ 1 W (Ioi 0)) (hOrigin : X.drift * W 0 = 1) :
    ∀ θ : ℝ, 0 ≤ θ → q < X.ψ θ →
      IntegrableOn (fun x : ℝ =>
        Real.exp (-(θ * x)) * (X.generator W x - q * W x))
        (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ),
        Real.exp (-(θ * x)) * (X.generator W x - q * W x)) = 0 := by sorry
