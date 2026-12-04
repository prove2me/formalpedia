-- Prove2me | Theorems.hex_c6.hex_35.Thm_GlobalTheory_UnfoldSemidirect_lintegral_fundamentalDomain_eq
-- name    : GlobalTheory.UnfoldSemidirect.lintegral_fundamentalDomain_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:49:36.263333+00:00
-- url     : https://prove2.me/theorems/c63564c7-7ea7-40af-93e5-51bb863a5d75
-- title:
--   Unfold Semidirect: lintegral fundamental Domain eq
-- statement:
--   The Unfold Semidirect construction uses the lintegral fundamental Domain eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingIntegralCountable.lean#L68-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldingIntegralCountable.lean#L68-L198

import Mathlib
import Definitions.hex_7b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOneStatement
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainUnfoldSubgroupStatement
import Definitions.hex_85.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldingIntegralCountable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.UnfoldSemidirect

theorem GlobalTheory.UnfoldSemidirect.lintegral_fundamentalDomain_eq : ∀ {G G₁ L Kt : Type} [Group G] [MeasurableSpace G] [Group G₁] [MeasurableSpace G₁] [MeasurableSpace L] [MeasurableSpace Kt]
    (μG : Measure G) (ν : Measure G₁) (μL : Measure L) (μK : Measure Kt) (N Q : Subgroup G) (Γ : Subgroup G₁) (μN : Measure N)
    (kk : Kt → G) (m : L → G₁ → G) (ι : G₁ → G) (w : L → ENNReal) (c : ENNReal) (dom : Set G₁) (𝓕 : Set N),
    Countable Q → Countable Γ → SFinite ν → SFinite μL →
    (∀ g : G, Measurable (g * ·)) → (∀ g : G₁, Measurable (g * ·)) → (∀ g : G, Measurable (· * g)) →
    Measurable (fun p : N × G₁ × L × Kt => p.1.1 * m p.2.2.1 p.2.1 * kk p.2.2.2) →
    Measurable w → (∀ l, w l ≠ 0) → (∀ l, w l ≠ ⊤) → μG.IsMulLeftInvariant →
    (∀ φ : G → ENNReal, Measurable φ →
      ∫⁻ g, φ g ∂μG = c * ∫⁻ k, ∫⁻ l, ∫⁻ g₀, ∫⁻ n, φ (n.1 * m l g₀ * kk k) * w l ∂μN ∂ν ∂μL ∂μK) →
    c ≠ 0 → c ≠ ⊤ →
    (∀ l g₀, ∀ γ ∈ Γ, m l (γ * g₀) = ι γ * m l g₀) → (∀ γ ∈ Γ, ι γ ∈ Q) → (∀ q ∈ Q, ∃! γ : Γ, (ι γ)⁻¹ * q ∈ N) →
    (∀ γ ∈ Γ, ∀ f : G → ENNReal, Measurable f → ∫⁻ n, f (n.1 * ι γ) ∂μN = ∫⁻ n, f (ι γ * n.1) ∂μN) →
    μN.IsMulLeftInvariant → IsFundamentalDomain (Q.subgroupOf N) 𝓕 μN → μN 𝓕 ≠ 0 → μN 𝓕 ≠ ⊤ →
    IsFundamentalDomain Γ dom ν → ν.IsMulLeftInvariant →
    ∀ 𝓓 : Set G, IsFundamentalDomain Q 𝓓 μG →
    ∀ φ : G → ENNReal, Measurable φ → (∀ q ∈ Q, ∀ g, φ (q * g) = φ g) → (∀ n ∈ N, ∀ g, φ (n * g) = φ g) →
      ∫⁻ g in 𝓓, φ g ∂μG = c * μN 𝓕 * ∫⁻ k, ∫⁻ l, ∫⁻ g₀ in dom, φ (m l g₀ * kk k) * w l ∂ν ∂μL ∂μK := by sorry
