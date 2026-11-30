-- Prove2me | Theorems.hex_7e.hex_34.Thm_SYK_MatrixAnalysis_contDiff_traceExp
-- name    : SYK.MatrixAnalysis.contDiff_traceExp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:17.378491+00:00
-- url     : https://prove2.me/theorems/7e342ffa-8b2d-594d-9512-59db399cf110
-- title:
--   Matrix Analysis: cont Diff trace Exp
-- statement:
--   Smoothness of the normalized trace exponential as a real map.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExpDerivatives.lean#L103-L124
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExpDerivatives.lean#L103-L124

module
public import Definitions.hex_82.hex_a8.Def_SYK_Analysis_Matrix_TraceExponential
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Definitions.hex_e0.hex_30.Def_SYK_Analysis_Matrix_TraceExpDerivatives
set_option autoImplicit true
@[expose] public section
public section
set_option autoImplicit false
noncomputable section
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator
open MeasureTheory
open SYK SYK.MatrixAnalysis
attribute [local instance] SYK.MatrixAnalysis.realNormedSpace
variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]
attribute [local instance] SYK.MatrixAnalysis._p2m_local_instance_b19f5eb327_88
attribute [local instance] SYK.MatrixAnalysis._p2m_local_instance_b19f5eb327_91
attribute [local instance] SYK.MatrixAnalysis._p2m_local_instance_b19f5eb327_94

theorem SYK.MatrixAnalysis.contDiff_traceExp :
    ContDiff ℝ ⊤ (traceExp : Matrix n n 𝕜 → 𝕜) := by sorry
