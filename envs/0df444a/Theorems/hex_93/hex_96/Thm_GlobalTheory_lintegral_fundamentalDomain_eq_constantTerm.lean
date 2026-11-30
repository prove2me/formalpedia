-- Prove2me | Theorems.hex_93.hex_96.Thm_GlobalTheory_lintegral_fundamentalDomain_eq_constantTerm
-- name    : GlobalTheory.lintegral_fundamentalDomain_eq_constantTerm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:45:58.823305+00:00
-- url     : https://prove2.me/theorems/9396bb50-eac6-4d01-90ba-6fca345306d9
-- title:
--   Global Theory: lintegral fundamental Domain eq constant Term
-- statement:
--   The Global Theory construction uses the lintegral fundamental Domain eq constant Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralFundamentalDomainEqConstantTerm.lean#L142-L231
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralFundamentalDomainEqConstantTerm.lean#L142-L231

import Mathlib
import Definitions.hex_8e.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndicatorTsumOne
import Definitions.hex_6d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainSubgroupMeasureConst
import Definitions.hex_d0.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFundamentalDomainEqConstantTerm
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
open GlobalTheory.CtAbs

theorem GlobalTheory.lintegral_fundamentalDomain_eq_constantTerm :
    ∀ {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G] (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    (N Γ : Subgroup G) [Countable Γ] (ν : Measure N) [SFinite ν] [ν.IsMulLeftInvariant], MeasurePreserving (fun u : N => u⁻¹) ν ν →
    (∀ γ ∈ Γ, ∀ u ∈ N, γ * u * γ⁻¹ ∈ N) →
    (∀ γ ∈ Γ, ∀ f : G → ENNReal, Measurable f → ∫⁻ u, f (u.1 * γ) ∂ν = ∫⁻ u, f (γ * u.1) ∂ν) →
    ∀ 𝓕 : Set N, IsFundamentalDomain (Γ.subgroupOf N) 𝓕 ν → ν 𝓕 = 1 → ∀ 𝓓 : Set G, IsFundamentalDomain Γ 𝓓 μ →
    ∀ φ : G → ENNReal, Measurable φ → (∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g) →
      ∫⁻ g in 𝓓, φ g ∂μ = ∫⁻ g in 𝓓, ∫⁻ u in 𝓕, φ (u.1 * g) ∂ν ∂μ := by sorry
