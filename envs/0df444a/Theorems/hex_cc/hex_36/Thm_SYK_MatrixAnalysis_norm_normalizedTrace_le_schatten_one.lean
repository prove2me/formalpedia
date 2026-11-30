-- Prove2me | Theorems.hex_cc.hex_36.Thm_SYK_MatrixAnalysis_norm_normalizedTrace_le_schatten_one
-- name    : SYK.MatrixAnalysis.norm_normalizedTrace_le_schatten_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:19.824223+00:00
-- url     : https://prove2.me/theorems/cc36929c-052e-54a8-b351-8f218ab34096
-- title:
--   Matrix Analysis: norm normalized Trace le schatten one
-- statement:
--   Trace is bounded by normalized Schatten 1-norm.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L400-L407
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L400-L407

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

theorem SYK.MatrixAnalysis.norm_normalizedTrace_le_schatten_one [Nonempty n]
    (A : Matrix n n 𝕜) :
    ‖normalizedTrace A‖ ≤ normalizedSchattenNorm 1 A := by sorry
