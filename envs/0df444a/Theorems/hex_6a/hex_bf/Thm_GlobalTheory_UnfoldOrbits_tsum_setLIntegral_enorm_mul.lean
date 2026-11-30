-- Prove2me | Theorems.hex_6a.hex_bf.Thm_GlobalTheory_UnfoldOrbits_tsum_setLIntegral_enorm_mul
-- name    : GlobalTheory.UnfoldOrbits.tsum_setLIntegral_enorm_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:55:42.757471+00:00
-- url     : https://prove2.me/theorems/6abf3066-527d-4771-ac89-29c0bfb5bd88
-- title:
--   Unfold Orbits: tsum set LIntegral enorm mul
-- statement:
--   The Unfold Orbits construction uses the tsum set LIntegral enorm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldIntegralFundamentalDomain.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnfoldIntegralFundamentalDomain.lean#L20-L28

import Mathlib
import Definitions.hex_c0.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnfoldIntegralFundamentalDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Pointwise
open GlobalTheory GlobalTheory.UnfoldOrbits
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem GlobalTheory.UnfoldOrbits.tsum_setLIntegral_enorm_mul (μ : Measure G) (𝓕 : Set G) {Q : Type} [Countable Q]
    (T : Q → G → ℂ) (f : G → ℂ) (hTm : ∀ q, AEStronglyMeasurable (T q) μ)
    (hfm : AEStronglyMeasurable f μ) :
    ∑' q, ∫⁻ x in 𝓕, ‖f x * T q x‖ₑ ∂μ = ∫⁻ x in 𝓕, ‖f x‖ₑ * ∑' q, ‖T q x‖ₑ ∂μ := by sorry
