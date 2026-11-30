-- Prove2me | Theorems.hex_94.hex_be.Thm_GlobalTheory_foldBound_le
-- name    : GlobalTheory.foldBound_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:28:13.438013+00:00
-- url     : https://prove2.me/theorems/94be97c3-cdbb-48ef-aaa8-95fcbbc6f4fd
-- title:
--   Global Theory: fold Bound le
-- statement:
--   The Global Theory construction uses the fold Bound le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingFundamentalDomainIntegral.lean#L143-L253
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingFundamentalDomainIntegral.lean#L143-L253

import Mathlib
import Definitions.hex_eb.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingFundamentalDomainIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory
open scoped Pointwise
open GlobalTheory
open GlobalTheory.FoldLe

theorem GlobalTheory.foldBound_le : ∀ {G G₁ L Kt : Type} [Group G] [MeasurableSpace G] [Group G₁] [MeasurableSpace G₁] [MeasurableSpace L] [MeasurableSpace Kt] (μG : Measure G) (ν : Measure G₁) (μL : Measure L) (μK : Measure Kt) (N Q : Subgroup G) (Γ : Subgroup G₁) (μN : Measure N) (kk : Kt → G) (m : L → G₁ → G) (ι : G₁ → G) (w : L → ℝ≥0∞) (c : ℝ≥0∞) (dom : Set G₁) (𝓕 : Set N), Countable Q → Countable Γ → SFinite ν → SFinite μL → SFinite μN → (∀ g : G, Measurable (g * ·)) → (∀ g : G₁, Measurable (g * ·)) → (∀ g : G, Measurable (· * g)) → Measurable (fun p : N × G₁ × L × Kt => p.1.1 * m p.2.2.1 p.2.1 * kk p.2.2.2) → Measurable w → (∀ l, w l ≠ 0) → (∀ l, w l ≠ ⊤) → μG.IsMulLeftInvariant → (∀ φ : G → ℝ≥0∞, Measurable φ → ∫⁻ g, φ g ∂μG = c * ∫⁻ k, ∫⁻ l, ∫⁻ g₀, ∫⁻ n, φ (n.1 * m l g₀ * kk k) * w l ∂μN ∂ν ∂μL ∂μK) → c ≠ 0 → c ≠ ⊤ → (∀ l g₀, ∀ γ ∈ Γ, m l (γ * g₀) = ι γ * m l g₀) → (∀ γ ∈ Γ, ι γ ∈ Q) → (∀ q ∈ Q, ∃! γ : Γ, (ι γ)⁻¹ * q ∈ N) → (∀ γ ∈ Γ, ∀ f : G → ℝ≥0∞, Measurable f → ∫⁻ n, f (n.1 * ι γ) ∂μN = ∫⁻ n, f (ι γ * n.1) ∂μN) → μN.IsMulLeftInvariant → IsFundamentalDomain (Q.subgroupOf N) 𝓕 μN → μN 𝓕 ≠ ⊤ → IsFundamentalDomain Γ dom ν → ν.IsMulLeftInvariant → ∀ 𝓓 : Set G, IsFundamentalDomain Q 𝓓 μG → ∀ f : G → ℝ≥0∞, AEMeasurable f μG → (∀ q ∈ Q, ∀ g, f (q * g) = f g) → (∀ n ∈ N, ∀ g, f (n * g) = f g) → ∫⁻ g in 𝓓, f g ∂μG ≤ c * μN 𝓕 * ∫⁻ k, ∫⁻ l, ∫⁻ g₀ in dom, f (m l g₀ * kk k) * w l ∂ν ∂μL ∂μK := by sorry
