-- Prove2me | Theorems.hex_c6.hex_53.Thm_GlobalTheory_lintegral_mul_lintegral_subgroup_swap
-- name    : GlobalTheory.lintegral_mul_lintegral_subgroup_swap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:35:27.00443+00:00
-- url     : https://prove2.me/theorems/c653cafc-f4ea-5c07-987e-05cf38d66fcd
-- title:
--   Global Theory: lintegral mul lintegral subgroup swap
-- statement:
--   The Global Theory construction uses the lintegral mul lintegral subgroup swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainIndependentIntegral.lean#L21-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FundamentalDomainIndependentIntegral.lean#L21-L52

import Mathlib
import Definitions.hex_12.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainIndependentIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory
variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]

theorem GlobalTheory.lintegral_mul_lintegral_subgroup_swap (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant]
    (H : Subgroup G) (ν : Measure H) [SFinite ν] (D : Set G) (hD : NullMeasurableSet D μ)
    (c : ENNReal) (hc : ∀ᵐ g ∂μ, ν {p : H | (p : G) * g ∈ D} = c)
    (f : G → ENNReal) (hf : AEMeasurable f μ) :
    c * ∫⁻ g, f g ∂μ = ∫⁻ p : H, ∫⁻ g, f g * D.indicator 1 ((p : G) * g) ∂μ ∂ν := by sorry
