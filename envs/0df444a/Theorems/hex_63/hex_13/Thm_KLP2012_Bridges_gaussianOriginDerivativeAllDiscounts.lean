-- Prove2me | Theorems.hex_63.hex_13.Thm_KLP2012_Bridges_gaussianOriginDerivativeAllDiscounts
-- name    : KLP2012.Bridges.gaussianOriginDerivativeAllDiscounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:20:16.338641+00:00
-- url     : https://prove2.me/theorems/6313b18d-43f4-57c9-869f-e5a7ea7d7a58
-- title:
--   Gaussian scale derivative at the origin for all nonnegative discounts
-- statement:
--   For positive Gaussian coefficient, the ordinary scale derivative tends from the right to two over the Gaussian variance, including zero discount.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
import Definitions.hex_c3.hex_38.Def_KLP2012_Model
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open KLP2012
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

theorem KLP2012.Bridges.gaussianOriginDerivativeAllDiscounts
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 ≤ q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W) :
  (0 < X.σ → Tendsto (deriv W) (𝓝[>] (0 : ℝ)) (𝓝 (2 / X.σ ^ 2))) := by sorry
