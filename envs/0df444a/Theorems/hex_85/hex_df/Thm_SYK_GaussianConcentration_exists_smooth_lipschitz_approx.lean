-- Prove2me | Theorems.hex_85.hex_df.Thm_SYK_GaussianConcentration_exists_smooth_lipschitz_approx
-- name    : SYK.GaussianConcentration.exists_smooth_lipschitz_approx
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:05:29.070742+00:00
-- url     : https://prove2.me/theorems/85dfbc23-1d60-55f2-a3a6-eaffa6a66890
-- title:
--   Gaussian Concentration: exists smooth lipschitz approx
-- statement:
--   Approximation of an `L`-Lipschitz function on a finite-dimensional Euclidean space by a
--   sequence of `C¹` functions with gradient bounded by `L`, uniform linear growth, and pointwise
--   convergence.  Obtained by convolution with a normalized `ContDiffBump` of shrinking radius.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Lipschitz.lean#L30-L136
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianConcentration/Lipschitz.lean#L30-L136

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

theorem SYK.GaussianConcentration.exists_smooth_lipschitz_approx {ι : Type*} [Fintype ι]
    (F : EuclideanSpace ℝ ι → ℝ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : LipschitzWith L.toNNReal F) :
    ∃ Fn : ℕ → EuclideanSpace ℝ ι → ℝ,
      (∀ n, ContDiff ℝ 1 (Fn n)) ∧
      (∀ n x, ‖gradient (Fn n) x‖ ≤ L) ∧
      (∀ n x, |Fn n x| ≤ (|F 0| + L) + L * ‖x‖) ∧
      (∀ x, Filter.Tendsto (fun n => Fn n x) Filter.atTop (nhds (F x))) := by sorry
