-- Prove2me | Theorems.hex_51.hex_da.Thm_UnitaryProducts_hasDerivWithinAt_walkLogIntegrand
-- name    : UnitaryProducts.hasDerivWithinAt_walkLogIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:53.881166+00:00
-- url     : https://prove2.me/theorems/51dab438-f456-52f4-a937-34edbe2d78d0
-- title:
--   Unitary Products: has Deriv Within At walk Log Integrand
-- statement:
--   The derivative of the logarithm integrand is $Z_uDZ_u$, as $u(V-1)Z_u = 1-Z_u$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L179-L198
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L179-L198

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

theorem UnitaryProducts.hasDerivWithinAt_walkLogIntegrand {V : ℝ → A} {D : A} {s t : ℝ}
    {S : Set ℝ} (hV : HasDerivWithinAt V D S s)
    (hu : IsUnit (1 + t • (V s - 1))) :
    HasDerivWithinAt (fun r ↦ (V r - 1) * walkLogResolvent (V r) t)
      (walkLogResolvent (V s) t * D * walkLogResolvent (V s) t) S s := by sorry
