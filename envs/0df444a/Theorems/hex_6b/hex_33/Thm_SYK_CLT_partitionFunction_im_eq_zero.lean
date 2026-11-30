-- Prove2me | Theorems.hex_6b.hex_33.Thm_SYK_CLT_partitionFunction_im_eq_zero
-- name    : SYK.CLT.partitionFunction_im_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:03:16.462646+00:00
-- url     : https://prove2.me/theorems/6b332745-7487-5293-b417-d5dfb0ddb52e
-- title:
--   CLT: partition Function im eq zero
-- statement:
--   The CLT construction uses the partition Function im eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L225-L235
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L225-L235

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Theorems.hex_d7.hex_45.Thm_SYK_partitionFunction_im_eq_zero

set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem SYK.CLT.partitionFunction_im_eq_zero (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ)) (β : ℝ)
    (g : CouplingSpace P.N P.q) :
    (partitionFunction P M (β : ℂ) g).im = 0 := by sorry
