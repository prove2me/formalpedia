-- Prove2me | Theorems.hex_b0.hex_f5.Thm_SYK_CLT_exists_realPartitionFunction_exp_bound
-- name    : SYK.CLT.exists_realPartitionFunction_exp_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:31.890305+00:00
-- url     : https://prove2.me/theorems/b0f5b7cf-e3f3-5272-bdfd-0fb467920c9e
-- title:
--   CLT: exists real Partition Function exp bound
-- statement:
--   The CLT construction uses the exists real Partition Function exp bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L305-L336
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/FiniteModel.lean#L305-L336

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

theorem SYK.CLT.exists_realPartitionFunction_exp_bound [Nonempty d] (P : Params)
    (M : MajoranaSystem P.N (Matrix d d ℂ)) (β : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ g : CouplingSpace P.N P.q,
      realPartitionFunction P M β g ≤ Real.exp (C * ‖g‖) := by sorry
