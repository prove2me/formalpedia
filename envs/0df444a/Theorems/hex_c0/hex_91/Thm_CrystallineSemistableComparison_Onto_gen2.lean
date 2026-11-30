-- Prove2me | Theorems.hex_c0.hex_91.Thm_CrystallineSemistableComparison_Onto_gen2
-- name    : CrystallineSemistableComparison.Onto.gen2
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:26:33.982271+00:00
-- url     : https://prove2.me/theorems/c091cca7-eea7-5194-9616-2adaff1dfcb4
-- title:
--   Onto: gen2
-- statement:
--   The Onto construction uses the gen2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/SumCoordBasisDual.lean#L33-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/CupSurjectivity/SumCoordBasisDual.lean#L33-L60

import Mathlib
import Definitions.hex_8e.hex_3b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CupSurjectivity_SumCoordBasisDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto

theorem CrystallineSemistableComparison.Onto.gen2 {K C V₁ V₂ W₁ W₂ : Type*} [Field K] [CommRing C] [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂] [AddCommGroup W₁] [Module K W₁] [AddCommGroup W₂] [Module K W₂] (κ : K →+* C) (h₁ : Module.Dual K V₁ →+ C) (h₁' : Module.Dual K W₁ →+ C) (h₂ : Module.Dual K V₂ →+ C) (h₂' : Module.Dual K W₂ →+ C) (l₁ : ∀ (k : K) φ, h₁ (k • φ) = κ k * h₁ φ) (l₁' : ∀ (k : K) φ, h₁' (k • φ) = κ k * h₁' φ) (l₂ : ∀ (k : K) φ, h₂ (k • φ) = κ k * h₂ φ) (l₂' : ∀ (k : K) φ, h₂' (k • φ) = κ k * h₂' φ) (ι₁ : W₁ →ₗ[K] V₁) (ι₂ : W₂ →ₗ[K] V₂) (n₁ : ∀ F, h₁ F = h₁' (F ∘ₗ ι₁)) (n₂ : ∀ F, h₂ F = h₂' (F ∘ₗ ι₂)) (B : V₁ →ₗ[K] V₂ →ₗ[K] K) {m₁ m₂ k₁ k₂ : ℕ} (B₁ : Module.Basis (Fin m₁) K V₁) (B₂ : Module.Basis (Fin m₂) K V₂) (b₁ : Module.Basis (Fin k₁) K W₁) (b₂ : Module.Basis (Fin k₂) K W₂) : ∑ σ, ∑ σ', h₁ (B₁.coord σ) * h₂ (B₂.coord σ') * κ (B (B₁ σ) (B₂ σ')) = ∑ s, ∑ s', h₁' (b₁.coord s) * h₂' (b₂.coord s') * κ (B (ι₁ (b₁ s)) (ι₂ (b₂ s'))) := by sorry
