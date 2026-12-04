-- Prove2me | Theorems.hex_ba.hex_6c.Thm_Formalism_FourierDecayAlt_P_PBL_block_iso
-- name    : Formalism.FourierDecayAlt.P.PBL.block_iso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:01:05.270632+00:00
-- url     : https://prove2.me/theorems/ba6cb055-b2f4-5d28-84a0-e7bba79e98c7
-- title:
--   PBL: block iso
-- statement:
--   The PBL construction uses the block iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L205-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L205-L248

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Finset
open scoped ComplexConjugate ComplexOrder
noncomputable section
variable {V : Type} [AddCommGroup V] [Module ℂ V] (Dv : V → Prop) (β : V → V → ℂ)

theorem Formalism.FourierDecayAlt.P.PBL.block_iso (h0 : Dv 0) (hadd : ∀ x y, Dv x → Dv y → Dv (x + y)) (hsmul : ∀ (c : ℂ) x, Dv x → Dv (c • x))
    (hl : ∀ x₁ x₂ y (c : ℂ), Dv x₁ → Dv x₂ → Dv y → β (x₁ + c • x₂) y = β x₁ y + c * β x₂ y)
    (hr : ∀ x y₁ y₂ (c : ℂ), Dv x → Dv y₁ → Dv y₂ → β x (y₁ + c • y₂) = β x y₁ + conj c * β x y₂)
    (hpos : ∀ x, Dv x → 0 ≤ β x x) (Vop : V → V) (hV : ∀ x, Dv x → Dv (Vop x))
    (hiso : ∀ x y, Dv x → Dv y → β (Vop x) (Vop y) = β x y) {α : Type} (Y : Finset α) (u : α → V)
    (hu : ∀ a, Dv (u a)) (c0 : ℝ) (hc0 : 0 ≤ c0) (a w : α → α → ℂ)
    (ha : ∀ p ∈ Y, ∀ q ∈ Y, a p q = c0 * β (u p) (u q)) (hw : ∀ p ∈ Y, ∀ q ∈ Y, w p q = c0 * β (Vop (u p)) (u q)) :
    KB.BlockPSD Y Y a w a := by sorry
