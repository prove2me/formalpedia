-- Prove2me | Theorems.hex_7d.hex_83.Thm_SYK_logPartition_centered_of_beta_zero
-- name    : SYK.logPartition_centered_of_beta_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:08:23.833101+00:00
-- url     : https://prove2.me/theorems/7d830db4-a9d9-5fe5-88cd-ea57127da053
-- title:
--   SYK: log Partition centered of beta zero
-- statement:
--   At β = 0 the centered log-partition function vanishes pointwise.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/Main.lean#L453-L460
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/Main.lean#L453-L460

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

theorem SYK.logPartition_centered_of_beta_zero
    {d : Type*} [Fintype d] [DecidableEq d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ))
    (hβ : β = 0) (J : CouplingSpace P.N P.q) :
    logPartition P β M J -
      ∫ K, logPartition P β M K ∂standardGaussianMeasure P.N P.q = 0 := by sorry
