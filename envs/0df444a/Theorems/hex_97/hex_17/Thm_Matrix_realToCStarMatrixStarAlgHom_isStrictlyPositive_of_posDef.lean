-- Prove2me | Theorems.hex_97.hex_17.Thm_Matrix_realToCStarMatrixStarAlgHom_isStrictlyPositive_of_posDef
-- name    : Matrix.realToCStarMatrixStarAlgHom_isStrictlyPositive_of_posDef
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:21:09.784438+00:00
-- url     : https://prove2.me/theorems/971723d6-15eb-5fc0-bff4-1f8466a51326
-- title:
--   Matrix: real To CStar Matrix Star Alg Hom is Strictly Positive of pos Def
-- statement:
--   The Matrix construction uses the real To CStar Matrix Star Alg Hom is Strictly Positive of pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L204-L212
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L204-L212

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

theorem Matrix.realToCStarMatrixStarAlgHom_isStrictlyPositive_of_posDef
    {X : Matrix n n ℝ} (hX : X.PosDef) :
    IsStrictlyPositive (realMatrixToCStarMatrixStarAlgHom (n := n) X) := by sorry
