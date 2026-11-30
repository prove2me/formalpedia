-- Prove2me | Theorems.hex_71.hex_f3.Thm_UpperTheory_mean_value_uniqueness
-- name    : UpperTheory.mean_value_uniqueness
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:32:55.333093+00:00
-- url     : https://prove2.me/theorems/71f33e32-3d9d-4057-abab-60d3e1613b1e
-- title:
--   Upper Theory: mean value uniqueness
-- statement:
--   The Upper Theory construction uses the mean value uniqueness property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MeanValueUniqueness.lean#L3-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/MeanValueUniqueness.lean#L3-L17

import Mathlib
import Definitions.hex_f0.hex_e4.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MeanValueUniqueness
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.mean_value_uniqueness :
    ∀ {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace K] [CompactSpace K]
        [MeasurableSpace K] [OpensMeasurableSpace K] (κ : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure κ]
        (a : K → G) (p : K → ℂ), Continuous a → Continuous p → ∀ φ ψ : G → ℂ, Continuous φ → Continuous ψ →
        (∀ g, ∫ k, p k * φ (g * a k) ∂κ = φ g) → (∀ g, ∫ k, p k * ψ (g * a k) ∂κ = ψ g) →
        ∀ g, ∫ k, p k * (φ + ψ) (g * a k) ∂κ = (φ + ψ) g := by sorry
