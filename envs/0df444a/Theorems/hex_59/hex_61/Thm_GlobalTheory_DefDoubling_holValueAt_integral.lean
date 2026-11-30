-- Prove2me | Theorems.hex_59.hex_61.Thm_GlobalTheory_DefDoubling_holValueAt_integral
-- name    : GlobalTheory.DefDoubling.holValueAt_integral
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:21:35.336132+00:00
-- url     : https://prove2.me/theorems/5961ce9b-1c7b-5153-a5ce-8c6b86a8b574
-- title:
--   Def Doubling: hol Value At integral
-- statement:
--   The Def Doubling construction uses the hol Value At integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsumEnormTermMulLeft.lean#L76-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TsumEnormTermMulLeft.lean#L76-L110

import Mathlib
import Definitions.hex_f0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolValueAtIntegralOfExpansion
import Definitions.hex_00.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateEqSumOfIsKFinite
import Definitions.hex_01.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumEnormTermMulLeft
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
variable {G G₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
  {i : G × G →* G₂} {P Γ₂ K₂ : Subgroup G₂} {Γ K : Subgroup G} [Countable Γ] {r : Γ → Γ₂}
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {𝓕 : Set G} {A : Finset G}
  {ι : Type} [Fintype ι] {kk : ι → G₂} {cc : ι → G₂ → ℂ}

theorem GlobalTheory.DefDoubling.holValueAt_integral (hi : Continuous i) (hΓ₂ : ∀ γ ∈ Γ, i (1, γ) ∈ Γ₂) (hK : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (hKK : ∀ k ∈ K, i (1, k) ∈ K₂)
    (hcov : ∀ x, ∃ a ∈ A, ∃ γ ∈ Γ, ∃ k ∈ K, x = γ * a * k) (h𝓕 : IsFundamentalDomain Γ 𝓕 μ)
    {Φ : ℂ → G₂ → ℂ} {σ : ℝ} (hΦ : ∀ s : ℂ, σ < s.re → LeftInv (P ⊓ Γ₂) (Φ s)) (hcc : ∀ j, Continuous (cc j))
    (hexp : ∀ s : ℂ, σ < s.re → ∀ g, ∀ k ∈ K₂, Φ s (g * k) = ∑ j, cc j k * Φ s (g * kk j))
    (hconv : ∀ s : ℂ, σ < s.re → ∀ g, CosetConv P Γ₂ (Φ s) g) {w : G → ℂ} (hwc : Continuous w)
    (hw1 : ∀ x, ‖w x‖ = 1) {s₀ : ℂ} {Ψ : G₂ → ℂ} (hΨ : ∀ g, HolValueAt (fun s => cosetSum P Γ₂ (Φ s) g) s₀ (Ψ g))
    (h : G) :
    IntegrableOn (fun x => Ψ (i (h, x)) * w x) 𝓕 μ ∧
      HolValueAt (fun s => ∫ x in 𝓕, cosetSum P Γ₂ (Φ s) (i (h, x)) * w x ∂μ) s₀ (∫ x in 𝓕, Ψ (i (h, x)) * w x ∂μ) := by sorry
