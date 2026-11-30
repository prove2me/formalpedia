-- Prove2me | Theorems.hex_6b.hex_4d.Thm_GlobalTheory_UnfoldPartial_unfold_of_nonopen_zero
-- name    : GlobalTheory.UnfoldPartial.unfold_of_nonopen_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:10:26.260213+00:00
-- url     : https://prove2.me/theorems/6b4d3c46-003d-5040-a749-adf62a9c2a16
-- title:
--   Unfold Partial: unfold of nonopen zero
-- statement:
--   The Unfold Partial construction uses the unfold of nonopen zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableTsumComplex.lean#L52-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MeasurableTsumComplex.lean#L52-L141

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Definitions.hex_6d.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableTsumComplex
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.UnfoldPartial
open Filter Set GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.DefDoubling
open scoped ENNReal

theorem GlobalTheory.UnfoldPartial.unfold_of_nonopen_zero {G G₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] (i : G × G →* G₂) (P Γ₂ : Subgroup G₂)
    (Γ : Subgroup G) [Countable Γ] (μ : Measure G) [μ.IsMulLeftInvariant] (𝓕 : Set G) (Φ : G₂ → ℂ) (f w c : G → ℂ)
    (hi : Continuous i) (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) (hΦ : LeftInv (P ⊓ Γ₂) Φ) (hΦc : Continuous Φ)
    (hΓ : ∀ δ ∈ Γ, i (1, δ) ∈ Γ₂) (hP : ∀ δ δ' : G, i (1, δ) * (i (1, δ'))⁻¹ ∈ P → δ = δ')
    (hconv : ∀ g, CosetConv P Γ₂ Φ g) (hf : Continuous f) (hfΓ : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x)
    (hwc : Continuous w) (hw : ∀ x y, w (x * y) = w x * w y) (hwΓ : ∀ γ ∈ Γ, w γ = 1) (hw1 : ∀ x, ‖w x‖ = 1)
    (hlaw : ∀ h y, Φ (i (h, h) * y) = c h * Φ y) (hcw : ∀ h, c h * w h = 1) (h : G)
    (hfin : ∫⁻ x in 𝓕, ‖f x‖ₑ * ∑' q, ‖term P Γ₂ Φ (i (h, x)) q‖ₑ ∂μ ≠ ⊤)
    (hnon : ∫ x in 𝓕, f x * (∑' q : {q : Cosets P Γ₂ // ¬ ∃ δ ∈ Γ, ((q.out : Γ₂) : G₂) * (i (1, δ))⁻¹ ∈ P},
      term P Γ₂ Φ (i (h, x)) q.1) * w x ∂μ = 0) :
    ∫ x in 𝓕, f x * (cosetSum P Γ₂ Φ (i (h, x)) * w x) ∂μ = ∫ g, Φ (i (1, g)) * w g * f (h * g) ∂μ := by sorry
