-- Prove2me | Theorems.hex_95.hex_dd.Thm_GlobalTheory_T_meromorphic_continuation_distinct_constants
-- name    : GlobalTheory.T.meromorphic_continuation_distinct_constants
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:31:23.008053+00:00
-- url     : https://prove2.me/theorems/95dd6911-3e1e-5466-90e3-437e1b6f90ca
-- title:
--   T: meromorphic continuation distinct constants
-- statement:
--   The T construction uses the meromorphic continuation distinct constants property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicContinuationDistinctConstantsStatement.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeromorphicContinuationDistinctConstantsStatement.lean#L6-L14

import Mathlib
import Definitions.hex_6b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicContinuationDistinctConstants
import Mathlib
import Definitions.hex_0a.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeromorphicContinuationDistinctConstantsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.meromorphic_continuation_distinct_constants : ∀ (Y : Type) (τ : Y → Y) (c₁ c₂ c₃ c₄ : ℂ → ℂ), Differentiable ℂ c₁ → Differentiable ℂ c₂ → Differentiable ℂ c₃ →
    Differentiable ℂ c₄ → ∀ (Ω Ω₁ : Set ℂ) (s₀ : ℂ), IsOpen Ω → IsPreconnected Ω → IsOpen Ω₁ → Ω₁.Nonempty → Ω₁ ⊆ Ω →
    s₀ ∈ Ω → c₁ s₀ ≠ c₂ s₀ → c₁ s₀ ≠ c₃ s₀ → c₁ s₀ ≠ c₄ s₀ → ∀ (Bf Fm : ℂ → Y → ℂ),
    (∀ y, ∀ s ∈ Ω, MeromorphicAt (Bf · y) s) → (∀ y, AnalyticAt ℂ (Bf · y) s₀) → (∀ y, DifferentiableOn ℂ (Fm · y) Ω) →
    (∀ s ∈ Ω₁, ∀ y, Fm s (τ y) = c₁ s * Fm s y) →
    (∀ s ∈ Ω₁, ∃ T₂ T₃ T₄ : Y → ℂ, (∀ y, Bf s y = Fm s y + T₂ y + T₃ y + T₄ y) ∧ (∀ y, T₂ (τ y) = c₂ s * T₂ y) ∧
      (∀ y, T₃ (τ y) = c₃ s * T₃ y) ∧ (∀ y, T₄ (τ y) = c₄ s * T₄ y)) →
    ∀ A Bb : Y → ℂ, (∀ y, Bf s₀ y = A y + Bb y) → (∀ y, A (τ y) = c₃ s₀ * A y) → (∀ y, Bb (τ y) = c₁ s₀ * Bb y) → Bb = Fm s₀ := by sorry
