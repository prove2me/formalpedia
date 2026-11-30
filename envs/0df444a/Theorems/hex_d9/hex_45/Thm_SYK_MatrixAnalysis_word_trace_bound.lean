-- Prove2me | Theorems.hex_d9.hex_45.Thm_SYK_MatrixAnalysis_word_trace_bound
-- name    : SYK.MatrixAnalysis.word_trace_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:33:04.821029+00:00
-- url     : https://prove2.me/theorems/d945dfe9-5446-546d-9325-56d1f11dfa37
-- title:
--   Matrix Analysis: word trace bound
-- statement:
--   The trace of a word is controlled by the trace of the corresponding power of `D`, when the
--   normalized Schatten norms of `D` are computed by traces of its powers.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L565-L583
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L565-L583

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

theorem SYK.MatrixAnalysis.word_trace_bound [Nonempty n] (D : Matrix n n 𝕜)
    (hD : ∀ l : ℕ, 1 ≤ l → normalizedSchattenNorm l D ^ l = ‖normalizedTrace (D ^ l)‖)
    (N : ℕ) (m : Fin N → Matrix n n 𝕜) (P : Fin N → Prop) [DecidablePred P]
    (hP : ∀ i, P i → m i = D) :
    ‖normalizedTrace (List.ofFn m).prod‖ ≤
      (∏ i, if P i then 1 else ‖m i‖) * ‖normalizedTrace (D ^ (Finset.univ.filter P).card)‖ := by sorry
