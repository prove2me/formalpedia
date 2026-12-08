-- Prove2me | Theorems.hex_a5.hex_5b.Thm_GlobalTheory_ThK_Bot_UnfFirst_unfold_hom
-- name    : GlobalTheory.ThK.Bot.UnfFirst.unfold_hom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T03:23:51.078366+00:00
-- url     : https://prove2.me/theorems/a55b3c39-504f-5b20-85f7-bf1458fb6261
-- title:
--   Unf First: unfold hom
-- statement:
--   The Unf First construction uses the unfold hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralDegenerateSectionHerm.lean#L30-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingIntegralDegenerateSectionHerm.lean#L30-L91

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_01.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TsumEnormTermMulLeft
import Definitions.hex_5d.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicOfDefinite
import Definitions.hex_94.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabOfDefinite
import Definitions.hex_21.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactOfIsStabDefinite
import Definitions.hex_7d.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulVecMemLatHatOfFinOne
import Definitions.hex_d0.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalEmbeddingPreservesRationalPoints
import Definitions.hex_4b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingEmbeddingSkewHermitian
import Definitions.hex_3b.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledUnitaryRationalEmbedding
import Definitions.hex_84.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralDegenerateSectionHerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.UnfFirst
open Set GlobalTheory.Eis GlobalTheory.AutomorphicL2Unitary GlobalTheory.DefDoubling
open scoped ENNReal
variable {G G₂ : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂] {j : G →* G₂} {P Γ₂ K₂ : Subgroup G₂} {Γ K : Subgroup G} [Countable Γ] {r : Γ → Γ₂}
  {μ : Measure G} [μ.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μ] {𝓕 : Set G} {A : Finset G}
  {ι : Type} [Fintype ι] {kk : ι → G₂} {cc : ι → G₂ → ℂ}

theorem GlobalTheory.ThK.Bot.UnfFirst.unfold_hom (hri : ∀ δ, (r δ : G₂) = j δ)
    (hr : Function.Bijective fun δ => mk (P.subgroupOf Γ₂) (r δ)) (hK : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (hKK : ∀ k ∈ K, j k ∈ K₂)
    (hcov : ∀ x, ∃ a ∈ A, ∃ γ ∈ Γ, ∃ k ∈ K, x = γ * a * k) (h𝓕 : IsFundamentalDomain Γ 𝓕 μ)
    {Φ : G₂ → ℂ} (hΦ : LeftInv (P ⊓ Γ₂) Φ) (hcc : ∀ l, Continuous fun k => cc l (j k))
    (hexp : ∀ g, ∀ k ∈ K₂, Φ (g * k) = ∑ l, cc l k * Φ (g * kk l)) (hconv : ∀ g, CosetConv P Γ₂ Φ g) :
    ∫ x in 𝓕, cosetSum P Γ₂ Φ (j x) ∂μ = ∫ g, Φ (j g) ∂μ := by sorry
