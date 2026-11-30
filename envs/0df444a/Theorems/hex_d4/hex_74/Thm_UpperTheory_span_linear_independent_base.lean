-- Prove2me | Theorems.hex_d4.hex_74.Thm_UpperTheory_span_linear_independent_base
-- name    : UpperTheory.span_linear_independent_base
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:22:42.319437+00:00
-- url     : https://prove2.me/theorems/d4744919-3682-44b6-b3e5-f7f8facec2e4
-- title:
--   Upper Theory: span linear independent base
-- statement:
--   The Upper Theory construction uses the span linear independent base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SpanLinearIndependentBase.lean#L3-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/SpanLinearIndependentBase.lean#L3-L73

import Mathlib
import Definitions.hex_33.hex_95.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanLinearIndependentBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.span_linear_independent_base :
    ∀ {A Ω C E V I : Type} [CommRing A] [Field Ω] [Field C] [AddCommGroup E] [Module Ω E] [AddCommGroup V]
          [Module C V] [Fintype I] {n : ℕ} (φ : A →+* Ω) (ψ : A →+* C) (κ : E ≃ₗ[Ω] (Fin n → Ω)) (κ' : V ≃ₗ[C] (Fin n → C))
          (F : I → E), Function.Injective φ → LinearIndependent Ω F →
          Submodule.span (↥φ.range) {e : E | ∃ a : Fin n → A, κ e = fun i => φ (a i)} =
            Submodule.span (↥φ.range) (Set.range F) →
          ∃ y : Module.Basis I C V, ∀ j, ∃ a : Fin n → A, (κ (F j) = fun i => φ (a i)) ∧ κ' (y j) = fun i => ψ (a i) := by sorry
