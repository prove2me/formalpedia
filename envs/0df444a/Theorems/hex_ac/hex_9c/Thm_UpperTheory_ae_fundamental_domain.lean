-- Prove2me | Theorems.hex_ac.hex_9c.Thm_UpperTheory_ae_fundamental_domain
-- name    : UpperTheory.ae_fundamental_domain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:30:58.680991+00:00
-- url     : https://prove2.me/theorems/ac9c1d09-0957-49a0-81e5-534e42f3e092
-- title:
--   Upper Theory: ae fundamental domain
-- statement:
--   The Upper Theory construction uses the ae fundamental domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AeFundamentalDomain.lean#L3-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/AeFundamentalDomain.lean#L3-L23

import Mathlib
import Definitions.hex_fb.hex_a4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AeFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.ae_fundamental_domain :
    ∀ {G Q : Type} [Group G] [MeasurableSpace G] [MeasurableMul G] [MeasurableSpace Q]
        (Γ : Subgroup G) [Countable Γ] (μ : MeasureTheory.Measure G) [μ.IsMulLeftInvariant] (D : Set G) (π : G → Q),
        Measurable π → (∀ (γ : Γ) (g : G), π ((γ : G) * g) = π g) → (∀ g : G, ∃ γ : Γ, (γ : G) * g ∈ D) →
        ∀ p : Q → Prop, (∀ᵐ q ∂(MeasureTheory.Measure.map π (μ.restrict D)), p q) → ∀ᵐ y ∂μ, p (π y) := by sorry
