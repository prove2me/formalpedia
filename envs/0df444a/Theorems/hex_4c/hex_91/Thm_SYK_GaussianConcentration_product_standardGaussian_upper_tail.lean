-- Prove2me | Theorems.hex_4c.hex_91.Thm_SYK_GaussianConcentration_product_standardGaussian_upper_tail
-- name    : SYK.GaussianConcentration.product_standardGaussian_upper_tail
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:05:28.557209+00:00
-- url     : https://prove2.me/theorems/4c91f83f-e875-5bc5-832f-13728cddb6a4
-- title:
--   Gaussian Concentration: product standard Gaussian upper tail
-- statement:
--   Upper-tail concentration for a positive Lipschitz constant.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Lipschitz.lean#L313-L340
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Lipschitz.lean#L313-L340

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

theorem SYK.GaussianConcentration.product_standardGaussian_upper_tail
    {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L t : ℝ)
    (hL : 0 < L) (ht : 0 < t)
    (hLip : LipschitzWith L.toNNReal F) :
    standardGaussianMeasureOnEuclidean ι
        {x | F x - ∫ y, F y ∂standardGaussianMeasureOnEuclidean ι > t} ≤
      ENNReal.ofReal (Real.exp (-t ^ 2 / (2 * L ^ 2))) := by sorry
