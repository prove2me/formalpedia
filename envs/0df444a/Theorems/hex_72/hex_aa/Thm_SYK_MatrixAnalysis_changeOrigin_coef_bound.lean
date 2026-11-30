-- Prove2me | Theorems.hex_72.hex_aa.Thm_SYK_MatrixAnalysis_changeOrigin_coef_bound
-- name    : SYK.MatrixAnalysis.changeOrigin_coef_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:34:14.708422+00:00
-- url     : https://prove2.me/theorems/72aab71d-9f60-5c4e-8276-1099a85747a9
-- title:
--   Matrix Analysis: change Origin coef bound
-- statement:
--   Bound on the Taylor coefficients of `a • τ ∘ exp` at a point `D` whose Schatten norms are
--   computed by traces of powers.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L706-L767
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L706-L767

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

theorem SYK.MatrixAnalysis.changeOrigin_coef_bound [Nonempty n] (D : Matrix n n 𝕜)
    (hD : ∀ l : ℕ, 1 ≤ l → normalizedSchattenNorm l D ^ l = ‖normalizedTrace (D ^ l)‖)
    (a : 𝕜) (S : ℝ) (hS : HasSum (fun l : ℕ => ‖normalizedTrace (D ^ l)‖ / (l ! : ℝ)) S)
    (k : ℕ) (w : Fin k → Matrix n n 𝕜) :
    ‖(((a • normalizedTraceCLM : Matrix n n 𝕜 →L[𝕜] 𝕜).compFormalMultilinearSeries
        (NormedSpace.expSeries 𝕜 (Matrix n n 𝕜))).changeOrigin D k) w‖ ≤
      ‖a‖ * (∏ i, ‖w i‖) / (k ! : ℝ) * S := by sorry
