-- Prove2me | Theorems.hex_7b.hex_79.Thm_SYK_MatrixAnalysis_DirectionalDerivative_iterDirectionalFDeriv_eq_iteratedFDeriv
-- name    : SYK.MatrixAnalysis.DirectionalDerivative.iterDirectionalFDeriv_eq_iteratedFDeriv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:22.989756+00:00
-- url     : https://prove2.me/theorems/7b79cda0-811d-5458-9247-909749bcc5dc
-- title:
--   Directional Derivative: iter Directional FDeriv eq iterated FDeriv
-- statement:
--   For smooth functions the iterated directional derivative is the iterated Fréchet derivative
--   evaluated at the list of directions.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExpDerivatives.lean#L50-L64
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExpDerivatives.lean#L50-L64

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
open SYK.MatrixAnalysis.DirectionalDerivative
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem SYK.MatrixAnalysis.DirectionalDerivative.iterDirectionalFDeriv_eq_iteratedFDeriv (f : E → F) (hf : ContDiff ℝ ⊤ f)
    (dirs : List E) (x : E) :
    iterDirectionalFDeriv f dirs x = iteratedFDeriv ℝ dirs.length f x (fun i => dirs.get i) := by sorry
