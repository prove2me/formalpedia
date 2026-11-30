-- Prove2me | Theorems.hex_82.hex_4a.Thm_Matrix_leftRightDenominatorMatrix_diagonal_inv
-- name    : Matrix.leftRightDenominatorMatrix_diagonal_inv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:49:25.72415+00:00
-- url     : https://prove2.me/theorems/824afe44-ad74-5b2d-b570-f4bb24f971d8
-- title:
--   Matrix: left Right Denominator Matrix diagonal inv
-- statement:
--   The inverse of the diagonal left/right denominator, in the `Ring.inverse` form used by
--   `Matrix.inv_diagonal`. Under pointwise nonzero hypotheses this specializes to scalar reciprocals.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L692-L696
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L692-L696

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
variable {n : Type*} [Fintype n] [DecidableEq n]

theorem Matrix.leftRightDenominatorMatrix_diagonal_inv
    (d e : n → ℝ) (t : ℝ) :
    (leftRightDenominatorMatrix (diagonal d) (diagonal e) t)⁻¹ =
      diagonal (Ring.inverse fun ij : n × n => d ij.2 + t * e ij.1) := by sorry
