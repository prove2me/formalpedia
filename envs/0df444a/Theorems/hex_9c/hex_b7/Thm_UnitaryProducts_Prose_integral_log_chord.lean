-- Prove2me | Theorems.hex_9c.hex_b7.Thm_UnitaryProducts_Prose_integral_log_chord
-- name    : UnitaryProducts.Prose.integral_log_chord
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:20:16.950655+00:00
-- url     : https://prove2.me/theorems/9cb7f6c7-de77-5bbd-9114-4f5fe846e7bf
-- title:
--   Prose: integral log chord
-- statement:
--   Lemma A.2: Mathlib's principal-log integral along the segment from `1` to `z`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L321-L325
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogHessian.lean#L321-L325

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
open UnitaryProducts.Prose

theorem UnitaryProducts.Prose.integral_log_chord {z : ℂ} (hz : z ∈ Complex.slitPlane) :
    (∫ u : ℝ in (0 : ℝ)..1, (z - 1) / (1 + (u : ℂ) * (z - 1))) = Complex.log z := by sorry
