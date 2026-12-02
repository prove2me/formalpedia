-- Prove2me | Theorems.hex_9e.hex_0d.Thm_UnitaryProducts_Paper_spectrumAvoidsOpenArc_iff_closedArc
-- name    : UnitaryProducts.Paper.spectrumAvoidsOpenArc_iff_closedArc
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:29:34.000429+00:00
-- url     : https://prove2.me/theorems/9e0d25f0-e895-51eb-8afe-edf45ea5a150
-- title:
--   Paper: spectrum Avoids Open Arc iff closed Arc
-- statement:
--   Avoiding the complementary open arc is equivalent to the spectral hypothesis of Lemma A.2
--   and the walk comparison, spectrum on the closed arc $[a(s), a(s) + w]$, with $w = 2\pi -
--   \vartheta$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/BandMultiplicity.lean#L82-L101
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/BandMultiplicity.lean#L82-L101

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_47.hex_1f.Def_UnitaryProducts_Walks_TrackedBands
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.spectrumAvoidsOpenArc_iff_closedArc (W : ℝ → 𝕄) (ϑ : ℝ) (a : ℝ → ℝ)
    (hW : (walk W 1).1) (hϑ : ϑ ≤ 2 * π) :
    spectrumAvoidsOpenArc W ϑ a ↔ 0 < ϑ ∧ ContinuousOn a (Icc (0 : ℝ) 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ spectrum ℂ (W s),
        ∃ θ ∈ Icc (a s) (a s+(2*π-ϑ)), z=Complex.exp (-Complex.I*(θ:ℂ)) := by sorry
