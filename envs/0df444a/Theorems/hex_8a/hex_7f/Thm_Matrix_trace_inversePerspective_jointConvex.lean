-- Prove2me | Theorems.hex_8a.hex_7f.Thm_Matrix_trace_inversePerspective_jointConvex
-- name    : Matrix.trace_inversePerspective_jointConvex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:23:05.132997+00:00
-- url     : https://prove2.me/theorems/8a7ff811-4380-5ca8-b529-aeeddd0db89d
-- title:
--   Matrix: trace inverse Perspective joint Convex
-- statement:
--   Trace-paired scalar form of joint convexity of the matrix inverse perspective.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L625-L643
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/MatrixInfra/MatCalc.lean#L625-L643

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
variable {m k : Type*} [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k]

theorem Matrix.trace_inversePerspective_jointConvex
    {X : Matrix m m ℝ} (hX : X.PosSemidef)
    {B₁ B₂ : Matrix m k ℝ} {D₁ D₂ : Matrix k k ℝ}
    (hD₁ : D₁.PosDef) (hD₂ : D₂.PosDef)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    let B := a • B₁ + b • B₂
    let D := a • D₁ + b • D₂
    trace (X * (B * D⁻¹ * Bᴴ)) ≤
      a * trace (X * (B₁ * D₁⁻¹ * B₁ᴴ)) +
        b * trace (X * (B₂ * D₂⁻¹ * B₂ᴴ)) := by sorry
