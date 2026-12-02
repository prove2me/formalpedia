-- Prove2me | Theorems.hex_7e.hex_fc.Thm_UnitaryProducts_Prose_hasDerivWithinAt_Icc_of_continuous_derivative
-- name    : UnitaryProducts.Prose.hasDerivWithinAt_Icc_of_continuous_derivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:32:14.465657+00:00
-- url     : https://prove2.me/theorems/7efc1b28-bb10-532a-b0ca-aee59f91fcca
-- title:
--   Prose: has Deriv Within At Icc of continuous derivative
-- statement:
--   Lemma A.2(ii), endpoint differentiation: continuous interior derivatives extend
--   to derivatives within the closed interval. This is used for both integral derivatives.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L143-L162
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/WalkLogLocal.lean#L143-L162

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

theorem UnitaryProducts.Prose.hasDerivWithinAt_Icc_of_continuous_derivative {F G : ℝ → A} {a b : ℝ}
    (hab : a < b) (hF : ContinuousOn F (Icc a b)) (hG : ContinuousOn G (Icc a b))
    (hd : ∀ s ∈ Ioo a b, HasDerivAt F (G s) s) {s : ℝ} (hs : s ∈ Icc a b) :
    HasDerivWithinAt F (G s) (Icc a b) s := by sorry
