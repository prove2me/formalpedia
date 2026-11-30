-- Prove2me | Theorems.hex_62.hex_34.Thm_SYK_MatrixAnalysis_abs_eigenvalues_le
-- name    : SYK.MatrixAnalysis.abs_eigenvalues_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:09.718218+00:00
-- url     : https://prove2.me/theorems/62344521-f4a1-5798-be56-b2d5e36cb1f0
-- title:
--   Matrix Analysis: abs eigenvalues le
-- statement:
--   The Matrix Analysis construction uses the abs eigenvalues le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L662-L675
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L662-L675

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

theorem SYK.MatrixAnalysis.abs_eigenvalues_le (H : Matrix n n 𝕜) (hH : H.IsHermitian) (j : n) :
    |hH.eigenvalues j| ≤ ‖H‖ := by sorry
