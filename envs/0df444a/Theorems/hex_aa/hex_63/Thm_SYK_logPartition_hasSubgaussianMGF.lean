-- Prove2me | Theorems.hex_aa.hex_63.Thm_SYK_logPartition_hasSubgaussianMGF
-- name    : SYK.logPartition_hasSubgaussianMGF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:08:16.663818+00:00
-- url     : https://prove2.me/theorems/aa633e9a-91e7-5a62-bee9-9001ef6456af
-- title:
--   SYK: log Partition has Subgaussian MGF
-- statement:
--   Sub-Gaussian MGF with parameter β²/q, including β = 0.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/Main.lean#L436-L450
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/SuperConcentration/Main.lean#L436-L450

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

theorem SYK.logPartition_hasSubgaussianMGF
    {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (P : Params) (β : NNReal) (M : MajoranaSystem P.N (Matrix d d ℂ)) :
    HasSubgaussianMGF
      (fun J => logPartition P β M J -
        ∫ K, logPartition P β M K ∂standardGaussianMeasure P.N P.q)
      (Real.toNNReal ((β : ℝ) ^ 2 / (P.q : ℝ)))
      (standardGaussianMeasure P.N P.q) := by sorry
