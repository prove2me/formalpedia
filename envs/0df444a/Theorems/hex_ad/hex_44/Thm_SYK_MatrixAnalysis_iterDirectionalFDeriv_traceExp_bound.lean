-- Prove2me | Theorems.hex_ad.hex_44.Thm_SYK_MatrixAnalysis_iterDirectionalFDeriv_traceExp_bound
-- name    : SYK.MatrixAnalysis.iterDirectionalFDeriv_traceExp_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:20.003465+00:00
-- url     : https://prove2.me/theorems/ad4490f9-99e5-5afe-9123-fcfa65f4fd53
-- title:
--   Matrix Analysis: iter Directional FDeriv trace Exp bound
-- statement:
--   General higher-derivative estimate for a Hermitian base point.
--
--   The proof uses the trace-exponential power series and Schatten bounds:
--   each inserted direction contributes only its operator norm. This is the
--   estimate used in `lem:Z-derivative-bound`; the manuscript proves it through
--   a repeated Duhamel integral, whose simplex representation is not formalized here.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExpDerivatives.lean#L233-L241
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExpDerivatives.lean#L233-L241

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

theorem SYK.MatrixAnalysis.iterDirectionalFDeriv_traceExp_bound
    [Nonempty n]
    (A : Matrix n n 𝕜) (hA : A.IsHermitian)
    (dirs : List (Matrix n n 𝕜)) :
    ‖DirectionalDerivative.iterDirectionalFDeriv traceExp dirs A‖ ≤
      (dirs.map (fun B => ‖B‖)).prod * ‖traceExp A‖ := by sorry
