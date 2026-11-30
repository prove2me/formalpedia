-- Prove2me | Theorems.hex_65.hex_bf.Thm_SYK_MatrixAnalysis_normalizedSchattenNorm_mul_le
-- name    : SYK.MatrixAnalysis.normalizedSchattenNorm_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:32:19.957495+00:00
-- url     : https://prove2.me/theorems/65bf03ae-a890-5e7e-b354-134af6bd4c69
-- title:
--   Matrix Analysis: normalized Schatten Norm mul le
-- statement:
--   Normalized Schatten Hölder inequality.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L410-L431
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Analysis/Matrix/TraceExponential.lean#L410-L431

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

theorem SYK.MatrixAnalysis.normalizedSchattenNorm_mul_le
    [Nonempty n]
    {p q r : ℝ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hrecip : 1 / r = 1 / p + 1 / q)
    (A B : Matrix n n 𝕜) :
    normalizedSchattenNorm r (A * B) ≤
      normalizedSchattenNorm p A * normalizedSchattenNorm q B := by sorry
