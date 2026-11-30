-- Prove2me | Theorems.hex_5c.hex_ac.Thm_GlobalTheory_DefDoubling_unfold_core
-- name    : GlobalTheory.DefDoubling.unfold_core
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T02:35:50.597804+00:00
-- url     : https://prove2.me/theorems/5cacb509-beaa-5379-94de-db6ff43ac946
-- title:
--   Def Doubling: unfold core
-- statement:
--   The Def Doubling construction uses the unfold core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L53-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolValueAtIntegralOfExpansion.lean#L53-L88

import Mathlib
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefDoubling
open MeasureTheory Filter Topology Set GlobalTheory.Eis GlobalTheory.Cont GlobalTheory.Doubling GlobalTheory.AutomorphicL2Unitary
open scoped ENNReal NNReal
variable {G G₂ : Type} [Group G] [Group G₂] (i : G × G →* G₂) {P Γ₂ : Subgroup G₂} {Γ : Subgroup G} {r : Γ → Γ₂}
variable [MeasurableSpace G] [MeasurableMul G] [Countable Γ] {μ : Measure G} [μ.IsMulLeftInvariant] {𝓕 : Set G}

theorem GlobalTheory.DefDoubling.unfold_core (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) {Φ : G₂ → ℂ} (hΦ : LeftInv (P ⊓ Γ₂) Φ)
    (hri : ∀ δ, (r δ : G₂) = i (1, δ)) (hr : Function.Bijective fun δ => mk (P.subgroupOf Γ₂) (r δ))
    {c : G → ℂ} (hlaw : ∀ h y, Φ (i (h, h) * y) = c h * Φ y) {w : G → ℂ} (hw : ∀ x y, w (x * y) = w x * w y)
    (hwΓ : ∀ γ ∈ Γ, w γ = 1) (hw1 : ∀ x, ‖w x‖ = 1) (hwm : AEStronglyMeasurable w μ)
    (hm : ∀ h, AEStronglyMeasurable (fun x => Φ (i (h, x))) μ) (h : G)
    (hfin : ∫⁻ x in 𝓕, ∑' δ : Γ, ‖Φ (i (h, δ * x))‖ₑ ∂μ ≠ ⊤) :
    Integrable (fun g => Φ (i (1, g)) * w g) μ ∧ IntegrableOn (fun x => cosetSum P Γ₂ Φ (i (h, x)) * w x) 𝓕 μ ∧
      ∫ x in 𝓕, cosetSum P Γ₂ Φ (i (h, x)) * w x ∂μ = c h * w h * ∫ g, Φ (i (1, g)) * w g ∂μ := by sorry
