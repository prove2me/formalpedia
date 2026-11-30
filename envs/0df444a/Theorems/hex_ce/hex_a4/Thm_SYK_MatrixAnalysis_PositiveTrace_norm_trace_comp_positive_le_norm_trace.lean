-- Prove2me | Theorems.hex_ce.hex_a4.Thm_SYK_MatrixAnalysis_PositiveTrace_norm_trace_comp_positive_le_norm_trace
-- name    : SYK.MatrixAnalysis.PositiveTrace.norm_trace_comp_positive_le_norm_trace
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:00.460712+00:00
-- url     : https://prove2.me/theorems/cea4bb18-4470-50bd-8761-4c0b69b9b2d5
-- title:
--   Positive Trace: norm trace comp positive le norm trace
-- statement:
--   The trace bound expressed using the trace of the positive operator.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L62-L74
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L62-L74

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
open SYK SYK.MatrixAnalysis SYK.MatrixAnalysis.PositiveTrace
variable {𝕜 E : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]

theorem SYK.MatrixAnalysis.PositiveTrace.norm_trace_comp_positive_le_norm_trace (P B : E →ₗ[𝕜] E)
    (hP : P.IsPositive) :
    ‖LinearMap.trace 𝕜 E (B ∘ₗ P)‖ ≤
      ‖B.toContinuousLinearMap‖ * ‖LinearMap.trace 𝕜 E P‖ := by sorry
