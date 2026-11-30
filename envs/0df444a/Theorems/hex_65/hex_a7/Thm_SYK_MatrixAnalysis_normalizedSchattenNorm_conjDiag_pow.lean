-- Prove2me | Theorems.hex_65.hex_a7.Thm_SYK_MatrixAnalysis_normalizedSchattenNorm_conjDiag_pow
-- name    : SYK.MatrixAnalysis.normalizedSchattenNorm_conjDiag_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:08.980151+00:00
-- url     : https://prove2.me/theorems/65a788a2-9218-58f2-af6c-f21cbdb61e0f
-- title:
--   Matrix Analysis: normalized Schatten Norm conj Diag pow
-- statement:
--   The Matrix Analysis construction uses the normalized Schatten Norm conj Diag pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L635-L642
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L635-L642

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

theorem SYK.MatrixAnalysis.normalizedSchattenNorm_conjDiag_pow (H : Matrix n n 𝕜)
    (hH : H.IsHermitian) (ν : n → ℝ) (hν : ∀ j, 0 ≤ ν j) (l : ℕ) (hl : 1 ≤ l) :
    normalizedSchattenNorm l (conjDiag H hH ν) ^ l = (∑ j, ν j ^ l) / Fintype.card n := by sorry
