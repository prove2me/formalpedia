-- Prove2me | Theorems.hex_d7.hex_dc.Thm_Matrix_cstarMatrix_nonneg_iff_matrix_nonneg
-- name    : Matrix.cstarMatrix_nonneg_iff_matrix_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:21:57.198354+00:00
-- url     : https://prove2.me/theorems/d7dc8e85-fc2c-544c-a431-fc5081bcc5a2
-- title:
--   Matrix: cstar Matrix nonneg iff matrix nonneg
-- statement:
--   The `CStarMatrix` spectral order agrees with the ordinary complex matrix order.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L143-L146
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L143-L146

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
omit [DecidableEq n]

theorem Matrix.cstarMatrix_nonneg_iff_matrix_nonneg (M : Matrix n n ℂ) :
    (0 : CStarMatrix n n ℂ) ≤ CStarMatrix.ofMatrix M ↔ (0 : Matrix n n ℂ) ≤ M := by sorry
