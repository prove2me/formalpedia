-- Prove2me | Theorems.hex_4d.hex_7d.Thm_GlobalTheory_CuspCompare_constTerm_iff
-- name    : GlobalTheory.CuspCompare.constTerm_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T05:38:38.553655+00:00
-- url     : https://prove2.me/theorems/4d7d3b30-3a42-5b52-8f03-ed384d8336e4
-- title:
--   Cusp Compare: const Term iff
-- statement:
--   The Cusp Compare construction uses the const Term iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L139-L221
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AdelicTransportMeasureFirst.lean#L139-L221

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a6.hex_27.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_TopfBasis
import Definitions.hex_b8.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsCuspHom
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_ee.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnipotentQuotientInvariantProbability
import Definitions.hex_8b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsAdelicUnitaryGroupModelsEquiv
import Definitions.hex_3e.hex_94.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicTransportMeasureFirst
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CuspCompare
open MeasureTheory Matrix
variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [SecondCountableTopology H] [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]

theorem GlobalTheory.CuspCompare.constTerm_iff {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SecondCountableTopology G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (ι : H →* G) (hι : Topology.IsClosedEmbedding ι) (Γ N : Set G) (hN : N = Set.range ι) (hΓc : Γ.Countable)
    (hfin : ∀ K : Set G, IsCompact K → (K ∩ Γ).Finite) (Λ : Subgroup H) (hΛ : ∀ h, h ∈ Λ ↔ ι h ∈ Γ)
    (C : Set G) (hC : IsCompact C) (hcov : ∀ m ∈ N, ∃ γ ∈ Γ ∩ N, γ⁻¹ * m ∈ C)
    (μG : Measure G) [μG.IsOpenPosMeasure] (f : G → ℂ) (hf : Continuous f) (hi : ∀ γ ∈ Γ, ∀ y, f (γ * y) = f y) :
    (∀ (μ : Measure H) (𝓕 : Set H), μ.IsHaarMeasure → IsFundamentalDomain Λ 𝓕 μ →
        ∀ g, ∫ n in 𝓕, f (ι n * g) ∂μ = 0) ↔
      ∀ ν : Measure G, (IsFiniteMeasure ν ∧ ν ≠ 0 ∧ ν Nᶜ = 0 ∧
        ∀ f : G → ℂ, (∀ γ ∈ Γ ∩ N, ∀ y, f (γ * y) = f y) → ∀ n₀ ∈ N, ∫ m, f (m * n₀) ∂ν = ∫ m, f m ∂ν) →
        ∀ᵐ x ∂μG, ∫ m, f (m * x) ∂ν = 0 := by sorry
