-- Prove2me | Theorems.hex_d2.hex_93.Thm_GlobalTheory_T_fundamental_domain_unfold_subgroup
-- name    : GlobalTheory.T.fundamental_domain_unfold_subgroup
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:27:13.570375+00:00
-- url     : https://prove2.me/theorems/d293f639-90a2-479a-b691-75b57f119032
-- title:
--   T: fundamental domain unfold subgroup
-- statement:
--   The T construction uses the fundamental domain unfold subgroup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainUnfoldSubgroupStatement.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainUnfoldSubgroupStatement.lean#L7-L17

import Mathlib
import Definitions.hex_e9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainUnfoldSubgroup
import Mathlib
import Definitions.hex_76.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainUnfoldSubgroupStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fundamental_domain_unfold_subgroup : ∀ {G G₁ : Type} [Group G] [MeasurableSpace G] [Group G₁] (N Q : Subgroup G) (Γ : Subgroup G₁)
    (μN : Measure N) (ι : G₁ → G) (𝓕 : Set N) (D : Set G) (h : G),
    Countable Q → Countable Γ → (∀ g : G, Measurable (g * ·)) →
    Measurable (fun n : N => n.1 * h) → MeasurableSet D →
    (∀ γ ∈ Γ, ι γ ∈ Q) → (∀ q ∈ Q, ∃! γ : Γ, (ι γ)⁻¹ * q ∈ N) →
    (∀ γ ∈ Γ, ∫⁻ n, D.indicator (1 : G → ENNReal) (n.1 * ι γ * h) ∂μN
      = ∫⁻ n, D.indicator (1 : G → ENNReal) (ι γ * n.1 * h) ∂μN) →
    μN.IsMulLeftInvariant → IsFundamentalDomain (Q.subgroupOf N) 𝓕 μN →
    ∑' γ : Γ, ∫⁻ n, D.indicator (1 : G → ENNReal) (n.1 * ι γ * h) ∂μN
      = ∫⁻ n in 𝓕, ∑' q : Q, D.indicator (1 : G → ENNReal) (q.1 * (n.1 * h)) ∂μN := by sorry
