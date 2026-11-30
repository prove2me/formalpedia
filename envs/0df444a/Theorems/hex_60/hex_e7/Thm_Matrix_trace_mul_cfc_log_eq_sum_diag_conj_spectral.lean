-- Prove2me | Theorems.hex_60.hex_e7.Thm_Matrix_trace_mul_cfc_log_eq_sum_diag_conj_spectral
-- name    : Matrix.trace_mul_cfc_log_eq_sum_diag_conj_spectral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:55.032029+00:00
-- url     : https://prove2.me/theorems/60e7a0ce-1105-58de-842a-70e2bfb107fa
-- title:
--   Matrix: trace mul cfc log eq sum diag conj spectral
-- statement:
--   The cross log trace term `tr(A log B)` written in the eigenbasis of the Hermitian matrix `B`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1520-L1542
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1520-L1542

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

theorem Matrix.trace_mul_cfc_log_eq_sum_diag_conj_spectral
    (A B : Matrix n n ℝ) (hB : B.IsHermitian) :
    trace (A * CFC.log B) =
      ∑ i, (star (hB.eigenvectorUnitary : Matrix n n ℝ) * A *
          (hB.eigenvectorUnitary : Matrix n n ℝ)) i i *
        Real.log (hB.eigenvalues i) := by sorry
