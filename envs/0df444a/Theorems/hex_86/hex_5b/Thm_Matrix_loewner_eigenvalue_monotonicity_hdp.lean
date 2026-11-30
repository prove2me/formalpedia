-- Prove2me | Theorems.hex_86.hex_5b.Thm_Matrix_loewner_eigenvalue_monotonicity_hdp
-- name    : Matrix.loewner_eigenvalue_monotonicity_hdp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:22:09.845537+00:00
-- url     : https://prove2.me/theorems/865b4aee-c1c9-56cc-b38d-3bba0e1e5acf
-- title:
--   Matrix: loewner eigenvalue monotonicity hdp
-- statement:
--   HDP Proposition 5.4.4(a), eigenvalue monotonicity for Loewner order.
--
--   The order `X ≤ Y` is Mathlib's scoped matrix Loewner order, i.e. `(Y - X).PosSemidef`. The
--   eigenvalues are the decreasingly ordered real eigenvalues obtained from the Euclidean linear map.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L243-L274
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L243-L274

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

theorem Matrix.loewner_eigenvalue_monotonicity_hdp
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hXY : X ≤ Y)
    (i : Fin (Fintype.card n)) :
    hX.eigenvaluesToEuclideanLin i ≤ hY.eigenvaluesToEuclideanLin i := by sorry
