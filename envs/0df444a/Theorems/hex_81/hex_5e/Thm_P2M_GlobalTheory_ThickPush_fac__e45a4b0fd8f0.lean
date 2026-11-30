-- Prove2me | Theorems.hex_81.hex_5e.Thm_P2M_GlobalTheory_ThickPush_fac__e45a4b0fd8f0
-- name    : P2M_GlobalTheory_ThickPush_fac__e45a4b0fd8f0
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:39:04.804802+00:00
-- url     : https://prove2.me/theorems/815edb34-a12d-5677-a107-754838af4d07
-- title:
--   P2 M Global Theory Thick Push fac  e45a4b0fd8f0: P2 M Global Theory Thick Push fac  e45a4b0fd8f0
-- statement:
--   The P2 M Global Theory Thick Push fac  e45a4b0fd8f0 construction uses the P2 M Global Theory Thick Push fac  e45a4b0fd8f0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPushoutThickeningsOfIsPullbackSections.lean#L133-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPushoutThickeningsOfIsPullbackSections.lean#L133-L140

import Mathlib
import Definitions.hex_8f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPushoutThickeningsOfIsPullbackSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThickPush
variable {Y₀ Y₁ Y₂ Y T : Scheme.{0}} {i₁ : Y₀ ⟶ Y₁} {i₂ : Y₀ ⟶ Y₂} {j₁ : Y₁ ⟶ Y} {j₂ : Y₂ ⟶ Y}
  (hw : i₁ ≫ j₁ = i₂ ≫ j₂) (hi₂ : Function.Surjective i₂) (hj : IsHomeomorph j₁)
  (hV : ∀ V : Y.Opens, IsPullback (j₁.app V) (j₂.app V) (i₁.appLE (j₁ ⁻¹ᵁ V) ((i₁ ≫ j₁) ⁻¹ᵁ V) le_rfl)
    (i₂.appLE (j₂ ⁻¹ᵁ V) ((i₁ ≫ j₁) ⁻¹ᵁ V) (by rw [hw]; exact le_rfl)))
  (g₁ : Y₁ ⟶ T) (g₂ : Y₂ ⟶ T) (hg : i₁ ≫ g₁ = i₂ ≫ g₂)

theorem P2M_GlobalTheory_ThickPush_fac__e45a4b0fd8f0 : j₁ ≫ desc hw hi₂ hj hV g₁ g₂ hg = g₁ := by sorry

alias «GlobalTheory».«ThickPush».«fac₁» := P2M_GlobalTheory_ThickPush_fac__e45a4b0fd8f0
