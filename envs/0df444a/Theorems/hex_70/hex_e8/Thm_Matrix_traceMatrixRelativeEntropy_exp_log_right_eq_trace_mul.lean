-- Prove2me | Theorems.hex_70.hex_e8.Thm_Matrix_traceMatrixRelativeEntropy_exp_log_right_eq_trace_mul
-- name    : Matrix.traceMatrixRelativeEntropy_exp_log_right_eq_trace_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:24:12.956141+00:00
-- url     : https://prove2.me/theorems/70e82569-a08e-5a83-8ed8-2e03a4be82ad
-- title:
--   Matrix: trace Matrix Relative Entropy exp log right eq trace mul
-- statement:
--   The Matrix construction uses the trace Matrix Relative Entropy exp log right eq trace mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1872-L1882
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1872-L1882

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

theorem Matrix.traceMatrixRelativeEntropy_exp_log_right_eq_trace_mul
    {H X : Matrix n n ℝ} (hH : H.IsHermitian) :
    let A : Matrix n n ℝ := exp (H + CFC.log X)
    traceMatrixRelativeEntropy A X = trace (A * H) := by sorry
