-- Prove2me | Theorems.hex_99.hex_8d.Thm_GlobalTheory_scheme_hom_ext_of_jointly_injective
-- name    : GlobalTheory.scheme_hom_ext_of_jointly_injective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:34:58.366264+00:00
-- url     : https://prove2.me/theorems/998d7b48-c4c5-5b7a-9bcc-e2320d4fcc61
-- title:
--   Global Theory: scheme hom ext of jointly injective
-- statement:
--   The Global Theory construction uses the scheme hom ext of jointly injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchemeHomExtOfJointlyInjective.lean#L6-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchemeHomExtOfJointlyInjective.lean#L6-L30

import Mathlib
import Definitions.hex_a9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchemeHomExtOfJointlyInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory

theorem GlobalTheory.scheme_hom_ext_of_jointly_injective : ∀ (Z Z₁ Z₂ X : Scheme.{0}) (e₁ : Z₁ ⟶ Z) (e₂ : Z₂ ⟶ Z), (∀ z : Z, (∃ z₁, e₁ z₁ = z) ∨ ∃ z₂, e₂ z₂ = z) → (∀ (W : Z.Opens) (a b : Γ(Z, W)), e₁.app W a = e₁.app W b → e₂.app W a = e₂.app W b → a = b) → ∀ f g : Z ⟶ X, e₁ ≫ f = e₁ ≫ g → e₂ ≫ f = e₂ ≫ g → f = g := by sorry
