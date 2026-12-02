-- Prove2me | Theorems.hex_d1.hex_c8.Thm_UnitaryProducts_Prose_continuousOn_integral_rectangle
-- name    : UnitaryProducts.Prose.continuousOn_integral_rectangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:15.940459+00:00
-- url     : https://prove2.me/theorems/d1c8a985-4cf2-5efa-864b-94b9540b4f76
-- title:
--   Prose: continuous On integral rectangle
-- statement:
--   Lemma A.2(ii), continuity under the integral: a continuous integrand on a
--   closed rectangle has a continuous parameter integral, including at its endpoints.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L119-L139
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L119-L139

module
public import Definitions.hex_28.hex_7e.Def_UnitaryProducts_Prose_UnitStepsWalks
public import Mathlib.Analysis.Calculus.FDeriv.Extend
public import Mathlib.Topology.MetricSpace.Thickening
public import Definitions.hex_09.hex_97.Def_UnitaryProducts_Prose_WalkLogLocal
set_option autoImplicit true
@[expose] public section
public section
open Real Complex Set Filter MeasureTheory UnitaryProducts.Corrector
open scoped Topology Matrix.Norms.L2Operator Pointwise
noncomputable section
open UnitaryProducts UnitaryProducts.Prose
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

theorem UnitaryProducts.Prose.continuousOn_integral_rectangle {F : ℝ → ℝ → A} {a b : ℝ}
    (hF : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun s ↦ ∫ u : ℝ in (0 : ℝ)..1, F s u) (Icc a b) := by sorry
