-- Prove2me | Theorems.hex_7e.hex_2b.Thm_RMT_matrixBernstein_chernoffExponent_optimizingLambda
-- name    : RMT.matrixBernstein_chernoffExponent_optimizingLambda
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T13:39:03.138433+00:00
-- url     : https://prove2.me/theorems/7e2bad1c-9ba4-5671-bd5d-34c3172bc865
-- title:
--   RMT: matrix Bernstein chernoff Exponent optimizing Lambda
-- statement:
--   The scalar exponent identity obtained by inserting HDP's optimizing value of `λ`.
--
--   This is the algebraic heart of the last step in the one-sided Bernstein tail. The hypothesis
--   `0 < σ_sq` keeps the optimizer strictly inside the MGF domain; the degenerate variance case
--   requires a limiting argument and is kept separate.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L473-L493
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/RMT/MatBern.lean#L473-L493

import Definitions.hex_c9.hex_71.Def_SLT_RMT_Lieb
import Mathlib.Probability.Independence.Basic
import Definitions.hex_dd.hex_6f.Def_SLT_RMT_MatBern
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators MatrixOrder Matrix.Norms.L2Operator Topology
noncomputable section
open RMT
variable {Ω : Type*} [MeasurableSpace Ω]
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_71
attribute [local instance] RMT._p2m_local_instance_f6f5cde0eb_72
omit [MeasurableSpace Ω]

theorem RMT.matrixBernstein_chernoffExponent_optimizingLambda
    {σ_sq K t : ℝ} (hσ : 0 < σ_sq) (hK : 0 ≤ K) (ht : 0 ≤ t) :
    -(matrixBernsteinOptimizingLambda σ_sq K t * t) +
        matrixBernsteinMgfRate K (matrixBernsteinOptimizingLambda σ_sq K t) * σ_sq =
      -(t ^ 2 / 2) / (σ_sq + K * t / 3) := by sorry
