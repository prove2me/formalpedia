-- Prove2me | Theorems.hex_81.hex_e4.Thm_Formalism_FourierDecayAlt_P_PBL_gram_psd
-- name    : Formalism.FourierDecayAlt.P.PBL.gram_psd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T15:56:10.230832+00:00
-- url     : https://prove2.me/theorems/81e44f3e-6c28-5ac3-aee5-0b05b9845904
-- title:
--   PBL: gram psd
-- statement:
--   The PBL construction uses the gram psd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L38-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/BlockOfChoices.lean#L38-L60

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_73.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfCauchySchwarz
import Definitions.hex_e6.hex_8c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWave
import Definitions.hex_1f.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BlockOfChoices
import Theorems.hex_a0.hex_95.Thm_Formalism_FourierDecayAlt_P_PBA_gram_psd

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

theorem Formalism.FourierDecayAlt.P.PBL.gram_psd (h0 : Dv 0) (hadd : ∀ x y, Dv x → Dv y → Dv (x + y)) (hsmul : ∀ (c : ℂ) x, Dv x → Dv (c • x))
    (hl : ∀ x₁ x₂ y (c : ℂ), Dv x₁ → Dv x₂ → Dv y → β (x₁ + c • x₂) y = β x₁ y + c * β x₂ y)
    (hr : ∀ x y₁ y₂ (c : ℂ), Dv x → Dv y₁ → Dv y₂ → β x (y₁ + c • y₂) = β x y₁ + conj c * β x y₂)
    (hpos : ∀ x, Dv x → 0 ≤ β x x) {α : Type} (Y : Finset α) (u : α → V) (hu : ∀ a, Dv (u a)) :
    TB.PSDOn Y (fun a b => β (u a) (u b)) := by sorry
