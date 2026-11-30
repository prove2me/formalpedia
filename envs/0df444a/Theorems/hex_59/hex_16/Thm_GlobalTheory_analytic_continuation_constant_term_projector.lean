-- Prove2me | Theorems.hex_59.hex_16.Thm_GlobalTheory_analytic_continuation_constant_term_projector
-- name    : GlobalTheory.analytic_continuation_constant_term_projector
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:13:20.86968+00:00
-- url     : https://prove2.me/theorems/59162cf7-8a44-5caa-87bd-7f24426dd8c9
-- title:
--   Global Theory: analytic continuation constant term projector
-- statement:
--   The Global Theory construction uses the analytic continuation constant term projector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicContinuationDistinctConstants.lean#L4-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicContinuationDistinctConstants.lean#L4-L65

import Mathlib
import Definitions.hex_6b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicContinuationDistinctConstants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology

theorem GlobalTheory.analytic_continuation_constant_term_projector : ∀ (Y : Type) (τ : Y → Y) (c₁ c₂ c₃ c₄ : ℂ → ℂ), Differentiable ℂ c₁ → Differentiable ℂ c₂ → Differentiable ℂ c₃ →
    Differentiable ℂ c₄ → ∀ (Ω Ω₁ : Set ℂ) (s₀ : ℂ), IsOpen Ω → IsPreconnected Ω → IsOpen Ω₁ → Ω₁.Nonempty → Ω₁ ⊆ Ω →
    s₀ ∈ Ω → c₁ s₀ ≠ c₂ s₀ → c₁ s₀ ≠ c₃ s₀ → c₁ s₀ ≠ c₄ s₀ → ∀ (Bf Fm : ℂ → Y → ℂ),
    (∀ y, ∀ s ∈ Ω, MeromorphicAt (Bf · y) s) → (∀ y, AnalyticAt ℂ (Bf · y) s₀) → (∀ y, DifferentiableOn ℂ (Fm · y) Ω) →
    (∀ s ∈ Ω₁, ∀ y, Fm s (τ y) = c₁ s * Fm s y) →
    (∀ s ∈ Ω₁, ∃ T₂ T₃ T₄ : Y → ℂ, (∀ y, Bf s y = Fm s y + T₂ y + T₃ y + T₄ y) ∧ (∀ y, T₂ (τ y) = c₂ s * T₂ y) ∧
      (∀ y, T₃ (τ y) = c₃ s * T₃ y) ∧ (∀ y, T₄ (τ y) = c₄ s * T₄ y)) →
    ∀ A Bb : Y → ℂ, (∀ y, Bf s₀ y = A y + Bb y) → (∀ y, A (τ y) = c₃ s₀ * A y) → (∀ y, Bb (τ y) = c₁ s₀ * Bb y) → Bb = Fm s₀ := by sorry
