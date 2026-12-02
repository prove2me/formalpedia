-- Prove2me | Theorems.hex_a3.hex_99.Thm_UnitaryProducts_contDiffOn_walkLogResolvent
-- name    : UnitaryProducts.contDiffOn_walkLogResolvent
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:19:50.105166+00:00
-- url     : https://prove2.me/theorems/a3998ba9-3613-5ec3-998c-220738b1bd38
-- title:
--   Unitary Products: cont Diff On walk Log Resolvent
-- statement:
--   Lemma A.2(ii): the resolvent is jointly `C²` in the path and chord parameters.
--   The inverse map is smooth on the units; the closed rectangle includes `u = 0`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L127-L141
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L127-L141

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

theorem UnitaryProducts.contDiffOn_walkLogResolvent {V : ℝ → A} {S : Set ℝ}
    (hV : ContDiffOn ℝ 2 V S)
    (hu : ∀ s ∈ S, ∀ u ∈ Icc (0 : ℝ) 1, IsUnit (1 + u • (V s - 1))) :
    ContDiffOn ℝ 2 (fun p : ℝ × ℝ ↦ walkLogResolvent (V p.1) p.2)
      (S ×ˢ Icc (0 : ℝ) 1) := by sorry
