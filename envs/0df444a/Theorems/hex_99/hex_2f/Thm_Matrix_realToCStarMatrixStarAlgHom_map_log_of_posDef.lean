-- Prove2me | Theorems.hex_99.hex_2f.Thm_Matrix_realToCStarMatrixStarAlgHom_map_log_of_posDef
-- name    : Matrix.realToCStarMatrixStarAlgHom_map_log_of_posDef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:21:08.957242+00:00
-- url     : https://prove2.me/theorems/992f3408-5c21-5b11-b5e8-0fb6482f9022
-- title:
--   Matrix: real To CStar Matrix Star Alg Hom map log of pos Def
-- statement:
--   The real-to-`CStarMatrix` inclusion commutes with logarithm on positive-definite matrices.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L184-L201
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L184-L201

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

theorem Matrix.realToCStarMatrixStarAlgHom_map_log_of_posDef {X : Matrix n n ℝ} (hX : X.PosDef) :
    realMatrixToCStarMatrixStarAlgHom (n := n) (CFC.log X) =
      CFC.log (realMatrixToCStarMatrixStarAlgHom (n := n) X) := by sorry
