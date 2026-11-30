-- Prove2me | Theorems.hex_63.hex_06.Thm_GlobalTheory_T_scheme_hom_ext_of_jointly_surjective_of_app_injective
-- name    : GlobalTheory.T.scheme_hom_ext_of_jointly_surjective_of_app_injective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:36:01.527932+00:00
-- url     : https://prove2.me/theorems/63061cc2-e839-5335-a082-7e9c6d741634
-- title:
--   T: scheme hom ext of jointly surjective of app injective
-- statement:
--   The T construction uses the scheme hom ext of jointly surjective of app injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchemeHomExtOfJointlyInjectiveStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchemeHomExtOfJointlyInjectiveStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchemeHomExtOfJointlyInjective
import Mathlib
import Definitions.hex_34.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchemeHomExtOfJointlyInjectiveStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.scheme_hom_ext_of_jointly_surjective_of_app_injective : ∀ (Z Z₁ Z₂ X : Scheme.{0}) (e₁ : Z₁ ⟶ Z) (e₂ : Z₂ ⟶ Z), (∀ z : Z, (∃ z₁, e₁ z₁ = z) ∨ ∃ z₂, e₂ z₂ = z) → (∀ (W : Z.Opens) (a b : Γ(Z, W)), e₁.app W a = e₁.app W b → e₂.app W a = e₂.app W b → a = b) → ∀ f g : Z ⟶ X, e₁ ≫ f = e₁ ≫ g → e₂ ≫ f = e₂ ≫ g → f = g := by sorry
