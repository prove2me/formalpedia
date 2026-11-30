-- Prove2me | Theorems.hex_d7.hex_58.Thm_GlobalTheory_T_isPushout_thickenings_of_isPullback_sections
-- name    : GlobalTheory.T.isPushout_thickenings_of_isPullback_sections
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:08:35.251522+00:00
-- url     : https://prove2.me/theorems/d7585aab-c477-4eda-8bbd-291b241384a0
-- title:
--   T: is Pushout thickenings of is Pullback sections
-- statement:
--   The T construction uses the is Pushout thickenings of is Pullback sections property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPushoutThickeningsOfIsPullbackSectionsStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPushoutThickeningsOfIsPullbackSectionsStatement.lean#L6-L7

import Mathlib
import Definitions.hex_8f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutThickeningsOfIsPullbackSections
import Mathlib
import Definitions.hex_f3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutThickeningsOfIsPullbackSectionsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isPushout_thickenings_of_isPullback_sections : ∀ (Y₀ Y₁ Y₂ : Scheme.{0}) (i₁ : Y₀ ⟶ Y₁) (i₂ : Y₀ ⟶ Y₂), IsClosedImmersion i₁ → IsClosedImmersion i₂ → Surjective i₁ → Surjective i₂ → ∀ (Y : Scheme.{0}) (j₁ : Y₁ ⟶ Y) (j₂ : Y₂ ⟶ Y) (hw : i₁ ≫ j₁ = i₂ ≫ j₂), IsClosedImmersion j₁ → IsClosedImmersion j₂ → Surjective j₁ → Surjective j₂ → (∀ V : Y.Opens, IsPullback (j₁.app V) (j₂.app V) (i₁.appLE (j₁ ⁻¹ᵁ V) ((i₁ ≫ j₁) ⁻¹ᵁ V) le_rfl) (i₂.appLE (j₂ ⁻¹ᵁ V) ((i₁ ≫ j₁) ⁻¹ᵁ V) (by rw [hw]; exact le_rfl))) → IsPushout i₁ i₂ j₁ j₂ := by sorry
