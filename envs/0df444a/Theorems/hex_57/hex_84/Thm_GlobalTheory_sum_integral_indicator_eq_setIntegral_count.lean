-- Prove2me | Theorems.hex_57.hex_84.Thm_GlobalTheory_sum_integral_indicator_eq_setIntegral_count
-- name    : GlobalTheory.sum_integral_indicator_eq_setIntegral_count
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:41:54.701779+00:00
-- url     : https://prove2.me/theorems/5784af19-97f7-5d90-b86d-ccd12d19d3d2
-- title:
--   Global Theory: sum integral indicator eq set Integral count
-- statement:
--   The Global Theory construction uses the sum integral indicator eq set Integral count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainUnfoldSubgroup.lean#L7-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainUnfoldSubgroup.lean#L7-L89

import Mathlib
import Definitions.hex_e9.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainUnfoldSubgroup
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
open GlobalTheory

theorem GlobalTheory.sum_integral_indicator_eq_setIntegral_count :
  ∀ {G G₁ : Type} [Group G] [MeasurableSpace G] [Group G₁] (N Q : Subgroup G) (Γ : Subgroup G₁)
    (μN : Measure N) (ι : G₁ → G) (𝓕 : Set N) (D : Set G) (h : G),
    Countable Q → Countable Γ → (∀ g : G, Measurable (g * ·)) →
    Measurable (fun n : N => n.1 * h) → MeasurableSet D →
    (∀ γ ∈ Γ, ι γ ∈ Q) → (∀ q ∈ Q, ∃! γ : Γ, (ι γ)⁻¹ * q ∈ N) →
    (∀ γ ∈ Γ, ∫⁻ n, D.indicator (1 : G → ENNReal) (n.1 * ι γ * h) ∂μN
      = ∫⁻ n, D.indicator (1 : G → ENNReal) (ι γ * n.1 * h) ∂μN) →
    μN.IsMulLeftInvariant → IsFundamentalDomain (Q.subgroupOf N) 𝓕 μN →
    ∑' γ : Γ, ∫⁻ n, D.indicator (1 : G → ENNReal) (n.1 * ι γ * h) ∂μN
      = ∫⁻ n in 𝓕, ∑' q : Q, D.indicator (1 : G → ENNReal) (q.1 * (n.1 * h)) ∂μN := by sorry
