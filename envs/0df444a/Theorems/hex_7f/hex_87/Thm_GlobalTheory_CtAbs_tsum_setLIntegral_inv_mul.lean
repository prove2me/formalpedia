-- Prove2me | Theorems.hex_7f.hex_87.Thm_GlobalTheory_CtAbs_tsum_setLIntegral_inv_mul
-- name    : GlobalTheory.CtAbs.tsum_setLIntegral_inv_mul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:20:35.716381+00:00
-- url     : https://prove2.me/theorems/7f874f97-0282-41a6-8262-e9c91e212b4c
-- title:
--   Ct Abs: tsum set LIntegral inv mul
-- statement:
--   The Ct Abs construction uses the tsum set LIntegral inv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralFundamentalDomainEqConstantTerm.lean#L43-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralFundamentalDomainEqConstantTerm.lean#L43-L134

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
open GlobalTheory GlobalTheory.CtAbs

theorem GlobalTheory.CtAbs.tsum_setLIntegral_inv_mul {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    [MeasurableInv G] (N Γ : Subgroup G) [Countable Γ] (ν : Measure N) [ν.IsMulLeftInvariant]
    (hinv : MeasurePreserving (fun u : N => u⁻¹) ν ν)
    (hnorm : ∀ γ ∈ Γ, ∀ u ∈ N, γ * u * γ⁻¹ ∈ N)
    (hconj : ∀ γ ∈ Γ, ∀ f : G → ENNReal, Measurable f →
      ∫⁻ u, f (u.1 * γ) ∂ν = ∫⁻ u, f (γ * u.1) ∂ν)
    (𝓕 : Set N) (h𝓕 : IsFundamentalDomain (Γ.subgroupOf N) 𝓕 ν)
    (β : G → ENNReal) (hβ : Measurable β) (g : G) :
    ∑' γ : Γ, ∫⁻ u in 𝓕, β ((u : G)⁻¹ * ((γ : G) * g)) ∂ν
      = ∫⁻ u in 𝓕, ∑' γ : Γ, β ((γ : G) * u * g) ∂ν := by sorry
