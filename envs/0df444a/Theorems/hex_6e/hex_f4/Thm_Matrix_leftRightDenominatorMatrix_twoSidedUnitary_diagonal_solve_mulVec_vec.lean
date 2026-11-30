-- Prove2me | Theorems.hex_6e.hex_f4.Thm_Matrix_leftRightDenominatorMatrix_twoSidedUnitary_diagonal_solve_mulVec_vec
-- name    : Matrix.leftRightDenominatorMatrix_twoSidedUnitary_diagonal_solve_mulVec_vec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:11.903152+00:00
-- url     : https://prove2.me/theorems/6ef4f9d0-cbc8-50b4-8196-077db62e1fb8
-- title:
--   Matrix: left Right Denominator Matrix two Sided Unitary diagonal solve mul Vec vec
-- statement:
--   The Matrix construction uses the left Right Denominator Matrix two Sided Unitary diagonal solve mul Vec vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L779-L805
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L779-L805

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

theorem Matrix.leftRightDenominatorMatrix_twoSidedUnitary_diagonal_solve_mulVec_vec
    (U V : unitaryGroup n ℝ) {d e : n → ℝ}
    (hd : ∀ i, 0 < d i) (he : ∀ i, 0 < e i)
    {t : ℝ} (ht : 0 ≤ t) (Y : Matrix n n ℝ) :
    let W : Matrix n n ℝ := fun i j => Y i j / (d i + t * e j)
    leftRightDenominatorMatrix
        (Unitary.conjStarAlgAut ℝ _ U (diagonal d))
        (Unitary.conjStarAlgAut ℝ _ V (diagonal e)) t *ᵥ
      vec ((U : Matrix n n ℝ) * W * star (V : Matrix n n ℝ)) =
        vec ((U : Matrix n n ℝ) * Y * star (V : Matrix n n ℝ)) := by sorry
