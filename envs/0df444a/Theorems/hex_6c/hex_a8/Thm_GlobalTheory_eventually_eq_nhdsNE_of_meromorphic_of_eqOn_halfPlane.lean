-- Prove2me | Theorems.hex_6c.hex_a8.Thm_GlobalTheory_eventually_eq_nhdsNE_of_meromorphic_of_eqOn_halfPlane
-- name    : GlobalTheory.eventually_eq_nhdsNE_of_meromorphic_of_eqOn_halfPlane
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:44:48.325924+00:00
-- url     : https://prove2.me/theorems/6ca8993c-27fc-4aee-b658-f5d4d5c12245
-- title:
--   Global Theory: eventually eq nhds NE of meromorphic of eq On half Plane
-- statement:
--   The Global Theory construction uses the eventually eq nhds NE of meromorphic of eq On half Plane property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyEqNhdsNEOfMeromorphicOfEqOnHalfPlane.lean#L20-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyEqNhdsNEOfMeromorphicOfEqOnHalfPlane.lean#L20-L49

import Mathlib
import Definitions.hex_ba.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyEqNhdsNEOfMeromorphicOfEqOnHalfPlane
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory

theorem GlobalTheory.eventually_eq_nhdsNE_of_meromorphic_of_eqOn_halfPlane : ∀ (f g : ℂ → ℂ) (σ₀ : ℝ),
    (∀ s₁ : ℂ, ∃ (k : ℕ) (r : ℝ) (H : ℂ → ℂ), 0 < r ∧ (∀ s ∈ Metric.ball s₁ r, s ≠ s₁ → H s = (s - s₁) ^ k * f s) ∧
      DifferentiableOn ℂ H (Metric.ball s₁ r)) →
    (∀ s₁ : ℂ, ∃ (k : ℕ) (r : ℝ) (H : ℂ → ℂ), 0 < r ∧ (∀ s ∈ Metric.ball s₁ r, s ≠ s₁ → H s = (s - s₁) ^ k * g s) ∧
      DifferentiableOn ℂ H (Metric.ball s₁ r)) →
    (∀ s : ℂ, σ₀ < s.re → f s = g s) → ∀ s : ℂ, ∀ᶠ t in 𝓝[≠] s, f t = g t := by sorry
