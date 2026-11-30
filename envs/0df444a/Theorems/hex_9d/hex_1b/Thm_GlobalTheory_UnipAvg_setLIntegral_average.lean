-- Prove2me | Theorems.hex_9d.hex_1b.Thm_GlobalTheory_UnipAvg_setLIntegral_average
-- name    : GlobalTheory.UnipAvg.setLIntegral_average
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:04:21.523811+00:00
-- url     : https://prove2.me/theorems/9d1bd450-4d62-4c34-a33d-97eae547e176
-- title:
--   Unip Avg: set LIntegral average
-- statement:
--   The Unip Avg construction uses the set LIntegral average property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsMulRightInvariantOfCovolumeOne.lean#L179-L243
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IsMulRightInvariantOfCovolumeOne.lean#L179-L243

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

theorem GlobalTheory.UnipAvg.setLIntegral_average (ι : U →* G) (hι : Function.Injective ι) (hιm : Measurable ι)
    (μ : Measure G) [SFinite μ] [μ.IsMulLeftInvariant] (ν : Measure U) [SigmaFinite ν] [ν.IsMulLeftInvariant]
    (Γ : Subgroup G) [Countable Γ] (U₀ : Subgroup U) (hle : ∀ b ∈ U₀, ι b ∈ Γ) (Γ₁ : Set G)
    (hcov : ∀ γ ∈ Γ, ∃ a ∈ Γ₁, ∃ b ∈ U₀, γ = a * ι b)
    (hconj : ∀ a ∈ Γ₁, ∃ c : U → U, MeasurePreserving c ν ν ∧ ∀ u, ι (c u) = a⁻¹ * ι u * a)
    {D : Set U} (hD : IsFundamentalDomain U₀ D ν) (hνD : ν D = 1)
    {𝓕 : Set G} (h𝓕 : IsFundamentalDomain Γ 𝓕 μ)
    (F : G → ℝ≥0∞) (hF : Measurable F) (hinv : ∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) :
    ∫⁻ g in 𝓕, F g ∂μ = ∫⁻ g in 𝓕, ∫⁻ u in D, F (ι u * g) ∂ν ∂μ := by sorry
