-- Prove2me | Theorems.hex_ba.hex_53.Thm_GlobalTheory_UnipAvg_lintegral_mul_tsum_weight
-- name    : GlobalTheory.UnipAvg.lintegral_mul_tsum_weight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:04:16.381407+00:00
-- url     : https://prove2.me/theorems/ba5390a9-663c-4eff-af79-111815bbba84
-- title:
--   Unip Avg: lintegral mul tsum weight
-- statement:
--   The Unip Avg construction uses the lintegral mul tsum weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsMulRightInvariantOfCovolumeOne.lean#L162-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsMulRightInvariantOfCovolumeOne.lean#L162-L177

import Mathlib
import Definitions.hex_b3.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMulRightInvariantOfCovolumeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal
open GlobalTheory GlobalTheory.UnipAvg
variable {G U : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] [MeasurableInv G]
  [Group U] [MeasurableSpace U] [MeasurableMul₂ U] [MeasurableInv U]
omit [MeasurableInv G]

theorem GlobalTheory.UnipAvg.lintegral_mul_tsum_weight (μ : Measure G) [μ.IsMulLeftInvariant] (Γ : Subgroup G) [Countable Γ] {𝓕 : Set G}
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) {β : G → ℝ≥0∞} (hβm : Measurable β)
    (hβ : ∀ f : G → ℝ≥0∞, ∫⁻ g in 𝓕, f g ∂μ = ∫⁻ g, β g * f g ∂μ) (ρ : G → ℝ≥0∞) (hρ : Measurable ρ) (w : G) :
    ∫⁻ g, ρ g * ∑' γ : Γ, β (γ * w * g) ∂μ = ∫⁻ g, ρ g ∂μ := by sorry
