-- Prove2me | Theorems.hex_55.hex_78.Thm_SYK_CLT_realPartitionFunction_continuous
-- name    : SYK.CLT.realPartitionFunction_continuous
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:08.971139+00:00
-- url     : https://prove2.me/theorems/5578d424-7f42-584d-a4b1-2e8d56574419
-- title:
--   CLT: real Partition Function continuous
-- statement:
--   The CLT construction uses the real Partition Function continuous property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L338-L346
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L338-L346

module
public import Definitions.hex_31.hex_d8.Def_SYK_Model_GaussianDisorder
public import Definitions.hex_3b.hex_e3.Def_SYK_Model_FiniteDimensionalGibbs
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT
variable {d : Type*} [Fintype d] [DecidableEq d]

theorem SYK.CLT.realPartitionFunction_continuous (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ)) (β : ℝ) :
    Continuous (realPartitionFunction P M β) := by sorry
