-- Prove2me | Theorems.hex_c1.hex_f6.Thm_Matrix_trace_rowMatrixOfVec_mul_mul_conjTranspose
-- name    : Matrix.trace_rowMatrixOfVec_mul_mul_conjTranspose
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:23.196153+00:00
-- url     : https://prove2.me/theorems/c1f61257-770f-5f43-aae4-518727ae8b09
-- title:
--   Matrix: trace row Matrix Of Vec mul mul conj Transpose
-- statement:
--   The Matrix construction uses the trace row Matrix Of Vec mul mul conj Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L890-L896
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L890-L896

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

theorem Matrix.trace_rowMatrixOfVec_mul_mul_conjTranspose
    {ι : Type*} [Fintype ι] (v : ι → ℝ) (M : Matrix ι ι ℝ) :
    trace (rowMatrixOfVec v * M * (rowMatrixOfVec v)ᴴ) =
      v ⬝ᵥ (M *ᵥ v) := by sorry
