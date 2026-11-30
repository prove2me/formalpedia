-- Prove2me | Theorems.hex_c3.hex_b9.Thm_GlobalTheory_T_unfold_integral_fundamental_domain
-- name    : GlobalTheory.T.unfold_integral_fundamental_domain
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:37:47.706381+00:00
-- url     : https://prove2.me/theorems/c3b9c6e3-3ad0-4d5c-9799-6a1c519d9eeb
-- title:
--   T: unfold integral fundamental domain
-- statement:
--   The T construction uses the unfold integral fundamental domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldIntegralFundamentalDomainStatement.lean#L6-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldIntegralFundamentalDomainStatement.lean#L6-L16

import Mathlib
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldIntegralFundamentalDomain
import Mathlib
import Definitions.hex_b1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldIntegralFundamentalDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unfold_integral_fundamental_domain : ∀ {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant] (𝓕 : Set G) (Q : Type) [Countable Q]
    (act : Q → Γ → Q) (T : Q → G → ℂ) (f : G → ℂ),
    IsFundamentalDomain Γ 𝓕 μ → (∀ q, act q 1 = q) → (∀ q a b, act (act q a) b = act q (a * b)) →
    (∀ q (δ : Γ) x, T q ((δ : G) * x) = T (act q δ) x) → (∀ q, AEStronglyMeasurable (T q) μ) →
    (∀ δ ∈ Γ, ∀ x, f (δ * x) = f x) → AEStronglyMeasurable f μ →
    ∫⁻ x in 𝓕, ‖f x‖ₑ * ∑' q, ‖T q x‖ₑ ∂μ ≠ ⊤ →
    (∀ q (S : Subgroup G), (∀ g, g ∈ S ↔ ∃ hg : g ∈ Γ, act q ⟨g, hg⟩ = q) → ∀ D : Set G, IsFundamentalDomain S D μ →
      IntegrableOn (fun x => f x * T q x) D μ → ∫ x in D, f x * T q x ∂μ = 0) →
    ∫ x in 𝓕, f x * ∑' q, T q x ∂μ = 0 := by sorry
