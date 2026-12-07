-- Prove2me | Theorems.hex_5d.hex_c8.Thm_GlobalTheory_T_isometryFamilies_derivatives_differ_by_scalar_at_zero
-- name    : GlobalTheory.T.isometryFamilies_derivatives_differ_by_scalar_at_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:32:11.198299+00:00
-- url     : https://prove2.me/theorems/5dc8d448-eab7-5dca-9c8a-2faeba89696c
-- title:
--   T: isometry Families derivatives differ by scalar at zero
-- statement:
--   The T construction uses the isometry Families derivatives differ by scalar at zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneParamIsometryFamiliesDifferByCharacterStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/OneParamIsometryFamiliesDifferByCharacterStatement.lean#L9-L10

import Mathlib
import Definitions.hex_58.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParamIsometryFamiliesDifferByCharacter
import Definitions.hex_7a.hex_e6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_RealMetaplecticRepresentation
import Definitions.hex_8b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsScalarOfCommuteSchrodingerOperatorsStatement
import Definitions.hex_db.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MultiplicativeHasDerivAtZeroStatement
import Definitions.hex_4c.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OneParamIsometryFamiliesDifferByCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.RealWeil MeasureTheory
open scoped SchwartzMap Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.isometryFamilies_derivatives_differ_by_scalar_at_zero : ∀ (l : Type) [Fintype l] (B : ℝ → (l ⊕ l → ℝ) → (l ⊕ l → ℝ)) (T U : ℝ → Sch l →ₗ[ℂ] Sch l) (Q : Sch l → EuclideanSpace ℝ l → ℂ), (∀ s t f, T (s + t) f = T s (T t f)) → (∀ f, T 0 f = f) → (∀ s t f, U (s + t) f = U s (U t f)) → (∀ f, U 0 f = f) → (∀ s t w, B (s + t) w = B s (B t w)) → (∀ w, B 0 w = w) → (∀ t w (f f₁ : Sch l), ⇑f₁ = rhoFun w ⇑f → ⇑(T t f₁) = rhoFun (B t w) ⇑(T t f)) → (∀ t w (f f₁ : Sch l), ⇑f₁ = rhoFun w ⇑f → ⇑(U t f₁) = rhoFun (B t w) ⇑(U t f)) → (∀ t f, ∫ x, ‖T t f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2) → (∀ t f, ∫ x, ‖U t f x‖ ^ 2 = ∫ x, ‖f x‖ ^ 2) → (∀ f y, Continuous fun t => T t f y) → (∀ f y, HasDerivAt (fun t => U t f y) (Q f y) 0) → ∃ c : ℂ, ∀ f y, HasDerivAt (fun t => T t f y) (Q f y + c * f y) 0 := by sorry
