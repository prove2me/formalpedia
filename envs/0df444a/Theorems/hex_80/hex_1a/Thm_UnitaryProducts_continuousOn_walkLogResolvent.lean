-- Prove2me | Theorems.hex_80.hex_1a.Thm_UnitaryProducts_continuousOn_walkLogResolvent
-- name    : UnitaryProducts.continuousOn_walkLogResolvent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:18:29.511991+00:00
-- url     : https://prove2.me/theorems/801a0fb8-36dd-52ac-9506-2bb59e38c2e1
-- title:
--   Unitary Products: continuous On walk Log Resolvent
-- statement:
--   $(s, u) \mapsto Z_u(V(s))$ is jointly continuous where $1 + u(V(s) - 1)$ is invertible.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L201-L214
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L201-L214

module
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Integral
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Definitions.hex_10.hex_4f.Def_UnitaryProducts_Comparison_EndpointFrame
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
set_option autoImplicit true
@[expose] public section
public section
open Real Set UnitaryProducts.Corrector Complex
open scoped Matrix.Norms.L2Operator
noncomputable section
open UnitaryProducts
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

theorem UnitaryProducts.continuousOn_walkLogResolvent {V : ℝ → A} {S : Set ℝ}
    (hV : ContinuousOn V S)
    (hu : ∀ s ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, IsUnit (1 + t • (V s - 1))) :
    ContinuousOn (fun p : ℝ × ℝ ↦ walkLogResolvent (V p.1) p.2)
      (S ×ˢ Icc (0 : ℝ) 1) := by sorry
