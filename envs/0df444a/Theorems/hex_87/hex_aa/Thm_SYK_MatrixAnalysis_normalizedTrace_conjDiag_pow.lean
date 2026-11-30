-- Prove2me | Theorems.hex_87.hex_aa.Thm_SYK_MatrixAnalysis_normalizedTrace_conjDiag_pow
-- name    : SYK.MatrixAnalysis.normalizedTrace_conjDiag_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:08.274261+00:00
-- url     : https://prove2.me/theorems/87aaaec8-337c-5b62-8e54-5f79623a1d29
-- title:
--   Matrix Analysis: normalized Trace conj Diag pow
-- statement:
--   The Matrix Analysis construction uses the normalized Trace conj Diag pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L606-L612
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L606-L612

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

theorem SYK.MatrixAnalysis.normalizedTrace_conjDiag_pow (H : Matrix n n 𝕜) (hH : H.IsHermitian) (ν : n → ℝ)
    (l : ℕ) :
    normalizedTrace (conjDiag H hH ν ^ l) =
      (((∑ j, ν j ^ l) / Fintype.card n : ℝ) : 𝕜) := by sorry
