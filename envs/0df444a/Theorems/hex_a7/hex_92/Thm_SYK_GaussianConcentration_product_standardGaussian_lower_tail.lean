-- Prove2me | Theorems.hex_a7.hex_92.Thm_SYK_GaussianConcentration_product_standardGaussian_lower_tail
-- name    : SYK.GaussianConcentration.product_standardGaussian_lower_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:05:33.957385+00:00
-- url     : https://prove2.me/theorems/a792360b-5c53-5ad2-9381-eb623d22a8ba
-- title:
--   Gaussian Concentration: product standard Gaussian lower tail
-- statement:
--   Lower-tail concentration for a positive Lipschitz constant.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Lipschitz.lean#L343-L355
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Lipschitz.lean#L343-L355

module
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_27.hex_d5.Def_SYK_Probability_GaussianConcentration_StandardGaussian
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Calculus.BumpFunction.Convolution
public import Definitions.hex_c2.hex_a6.Def_SYK_Probability_GaussianConcentration_Smooth
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal
open SYK SYK.GaussianConcentration

theorem SYK.GaussianConcentration.product_standardGaussian_lower_tail
    {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L t : ℝ)
    (hL : 0 < L) (ht : 0 < t)
    (hLip : LipschitzWith L.toNNReal F) :
    standardGaussianMeasureOnEuclidean ι
        {x | (∫ y, F y ∂standardGaussianMeasureOnEuclidean ι) - F x > t} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * L ^ 2))) := by sorry
