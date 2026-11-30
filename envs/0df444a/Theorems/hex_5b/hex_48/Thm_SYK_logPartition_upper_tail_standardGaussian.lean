-- Prove2me | Theorems.hex_5b.hex_48.Thm_SYK_logPartition_upper_tail_standardGaussian
-- name    : SYK.logPartition_upper_tail_standardGaussian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:08:09.498599+00:00
-- url     : https://prove2.me/theorems/5b4818c2-0cca-5984-8415-54c6ecb0ba3a
-- title:
--   SYK: log Partition upper tail standard Gaussian
-- statement:
--   The upper-tail concentration estimate for the product standard Gaussian
--   coupling measure, with the SYK Lipschitz bound proved internally.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/Main.lean#L371-L388
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/Main.lean#L371-L388

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Mathlib.Probability.Moments.SubGaussian
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Analysis.Matrix.Order
public import Definitions.hex_6f.hex_d6.Def_SYK_Probability_GaussianConcentration_Lipschitz
public import Definitions.hex_d5.hex_5d.Def_SYK_SuperConcentration_MajoranaBound
public import Definitions.hex_76.hex_ec.Def_SYK_SuperConcentration_Main
set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators ComplexOrder ENNReal NNReal
open scoped MatrixOrder
open scoped Matrix.Norms.Operator
open MeasureTheory
open ProbabilityTheory
open SYK
open GaussianConcentration

theorem SYK.logPartition_upper_tail_standardGaussian
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (hβ : (β : ℝ) ≠ 0)
    (t : ℝ) (ht : 0 < t) :
    standardGaussianMeasure P.N P.q
        {J | logPartition P β M J -
          ∫ K, logPartition P β M K
            ∂standardGaussianMeasure P.N P.q > t} ≤
      ENNReal.ofReal
        (Real.exp
          (-(P.q : ℝ) * t ^ 2 / (2 * (β : ℝ) ^ 2))) := by sorry
