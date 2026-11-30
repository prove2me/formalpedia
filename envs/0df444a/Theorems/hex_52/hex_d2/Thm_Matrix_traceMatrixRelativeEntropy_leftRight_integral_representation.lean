-- Prove2me | Theorems.hex_52.hex_d2.Thm_Matrix_traceMatrixRelativeEntropy_leftRight_integral_representation
-- name    : Matrix.traceMatrixRelativeEntropy_leftRight_integral_representation
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:21:46.7215+00:00
-- url     : https://prove2.me/theorems/52d2e3a3-269b-5eab-865f-0f860ffcec03
-- title:
--   Matrix: trace Matrix Relative Entropy left Right integral representation
-- statement:
--   The Matrix construction uses the trace Matrix Relative Entropy left Right integral representation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1671-L1712
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L1671-L1712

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

theorem Matrix.traceMatrixRelativeEntropy_leftRight_integral_representation
    {A B : Matrix n n ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    traceMatrixRelativeEntropy A B =
      trace (A - B) +
        ∫ t in Set.Ioi (0 : ℝ),
          (t / (1 + t) ^ 2) * leftRightRelativeEntropyIntegrand t A B := by sorry
