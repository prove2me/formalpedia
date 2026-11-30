-- Prove2me | Theorems.hex_d5.hex_4d.Thm_Matrix_continuousWithinAt_liebTraceFunction
-- name    : Matrix.continuousWithinAt_liebTraceFunction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:26:13.106916+00:00
-- url     : https://prove2.me/theorems/d54d59e0-d808-5dff-92c3-f8ded0e14372
-- title:
--   Matrix: continuous Within At lieb Trace Function
-- statement:
--   Pointwise form of continuity of the Lieb trace function on the positive-definite domain.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L488-L492
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L488-L492

import Definitions.hex_7e.hex_6f.Def_SLT_MatrixInfra_CourantFischer
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Vec
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd
import Definitions.hex_36.hex_b1.Def_SLT_MatrixInfra_MatCalc
set_option autoImplicit false
open scoped BigOperators ComplexOrder Kronecker MatrixOrder Matrix.Norms.L2Operator Topology
open MeasureTheory
open NormedSpace
open Module
open Filter
noncomputable section
open Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem Matrix.continuousWithinAt_liebTraceFunction
    (H : Matrix n n ℝ) {X : Matrix n n ℝ}
    (hX : X ∈ positiveDefiniteSymmetricMatrices n) :
    ContinuousWithinAt (liebTraceFunction H) (positiveDefiniteSymmetricMatrices n) X := by sorry
