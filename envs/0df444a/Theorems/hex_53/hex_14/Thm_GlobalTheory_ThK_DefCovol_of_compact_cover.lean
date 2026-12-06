-- Prove2me | Theorems.hex_53.hex_14.Thm_GlobalTheory_ThK_DefCovol_of_compact_cover
-- name    : GlobalTheory.ThK.DefCovol.of_compact_cover
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:21:17.394677+00:00
-- url     : https://prove2.me/theorems/53146a7a-706d-5ecd-8b79-ac7221996832
-- title:
--   Def Covol: of compact cover
-- statement:
--   The Def Covol construction uses the of compact cover property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicFundamentalDomainHaarSecond.lean#L16-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AnisotropicFundamentalDomainHaarSecond.lean#L16-L34

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_dc.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicDoubleCosetFinite
import Definitions.hex_9b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnisotropicFundamentalDomainHaarSecond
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DefCovol
open scoped Pointwise

theorem GlobalTheory.ThK.DefCovol.of_compact_cover {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] [SecondCountableTopology G] (Γ : Subgroup G) [Countable Γ] (C : Set G) (hC : IsCompact C)
    (hcov : ∀ h : G, ∃ γ ∈ Γ, ∃ s ∈ C, h = γ * s) (μ : Measure G) [μ.IsHaarMeasure] (𝓕 : Set G)
    (h𝓕 : IsFundamentalDomain Γ 𝓕 μ) :
    μ 𝓕 < ⊤ ∧ ∀ φ : G → ℂ, Continuous φ → (∀ γ ∈ Γ, ∀ h, φ (γ * h) = φ h) → ∃ M : ℝ, ∀ h, ‖φ h‖ ≤ M := by sorry
