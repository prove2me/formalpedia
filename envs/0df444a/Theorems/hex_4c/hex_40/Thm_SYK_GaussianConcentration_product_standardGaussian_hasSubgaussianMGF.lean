-- Prove2me | Theorems.hex_4c.hex_40.Thm_SYK_GaussianConcentration_product_standardGaussian_hasSubgaussianMGF
-- name    : SYK.GaussianConcentration.product_standardGaussian_hasSubgaussianMGF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:05:37.925261+00:00
-- url     : https://prove2.me/theorems/4c40aab1-94cf-5c04-8218-9191f5a8a281
-- title:
--   Gaussian Concentration: product standard Gaussian has Subgaussian MGF
-- statement:
--   The centered Lipschitz function of a standard Gaussian vector has a
--   sub-Gaussian moment-generating function with parameter `L ^ 2`, including
--   the degenerate case `L = 0`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Lipschitz.lean#L286-L310
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Lipschitz.lean#L286-L310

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

theorem SYK.GaussianConcentration.product_standardGaussian_hasSubgaussianMGF
    {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : LipschitzWith L.toNNReal F) :
    HasSubgaussianMGF
      (fun x => F x - ∫ y, F y ∂standardGaussianMeasureOnEuclidean ι)
      (Real.toNNReal (L ^ 2)) (standardGaussianMeasureOnEuclidean ι) := by sorry
