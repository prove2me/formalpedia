-- Prove2me | Theorems.hex_d1.hex_e3.Thm_SYK_MatrixAnalysis_conjDiag_add_const
-- name    : SYK.MatrixAnalysis.conjDiag_add_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:31:57.04756+00:00
-- url     : https://prove2.me/theorems/d1e3081c-802f-527d-ac03-ff59496758a8
-- title:
--   Matrix Analysis: conj Diag add const
-- statement:
--   The Matrix Analysis construction uses the conj Diag add const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L644-L660
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L644-L660

module
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_d3.hex_2c.Def_SYK_Analysis_Matrix_SingularValues
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace
open scoped Matrix.Norms.L2Operator
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
open scoped Nat

theorem SYK.MatrixAnalysis.conjDiag_add_const (H : Matrix n n 𝕜) (hH : H.IsHermitian) (c : ℝ) :
    conjDiag H hH (fun j => hH.eigenvalues j + c) = H + ((c : ℝ) : 𝕜) • (1 : Matrix n n 𝕜) := by sorry
