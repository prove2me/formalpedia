-- Prove2me | Theorems.hex_9a.hex_3d.Thm_Matrix_loewner_trace_functionalCalculus_monotonicity_hdp
-- name    : Matrix.loewner_trace_functionalCalculus_monotonicity_hdp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:22:13.180154+00:00
-- url     : https://prove2.me/theorems/9a3d9bd6-9e9e-58df-81a7-44dae00fca0a
-- title:
--   Matrix: loewner trace functional Calculus monotonicity hdp
-- statement:
--   HDP Proposition 5.4.4(b), trace monotonicity for weakly increasing scalar functions.
--
--   The conclusion is stated through `spectralTrace`, i.e. `tr f(X) = Σᵢ f(λᵢ(X))`.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L301-L307
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L301-L307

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

theorem Matrix.loewner_trace_functionalCalculus_monotonicity_hdp
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) (hXY : X ≤ Y)
    {f : ℝ → ℝ} (hf : Monotone f) :
    spectralTrace hX f ≤ spectralTrace hY f := by sorry
