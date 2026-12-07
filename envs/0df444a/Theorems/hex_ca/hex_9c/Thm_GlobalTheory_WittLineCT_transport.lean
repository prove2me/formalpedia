-- Prove2me | Theorems.hex_ca.hex_9c.Thm_GlobalTheory_WittLineCT_transport
-- name    : GlobalTheory.WittLineCT.transport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:35:49.137494+00:00
-- url     : https://prove2.me/theorems/ca9ce4ff-2eb2-5f16-a2f8-80bde85928b4
-- title:
--   Witt Line CT: transport
-- statement:
--   The Witt Line CT construction uses the transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIsotropicVectors.lean#L20-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermIsotropicVectors.lean#L20-L67

import Mathlib
import Definitions.hex_30.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryMovesIsotropicLineToScalarStatement
import Definitions.hex_08.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsotropicVectorNonzeroPairingsStatement
import Definitions.hex_96.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalConjugateUnipotentRadicalStatement
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_af.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPurelyImaginaryElement
import Definitions.hex_b3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHermNDSmulSkewForm
import Definitions.hex_33.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermIsotropicVectors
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.WittLineCT

theorem GlobalTheory.WittLineCT.transport {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    (Γ U₀ U : Subgroup G) (g₀ : G) (hg₀ : g₀ ∈ Γ) (hin : ∀ v ∈ U₀, g₀ * v * g₀⁻¹ ∈ U)
    (hout : ∀ v ∈ U, g₀⁻¹ * v * g₀ ∈ U₀) (φ : G → ℂ) (hφ : ∀ γ ∈ Γ, ∀ g, φ (γ * g) = φ g)
    (h : ∀ (μ : Measure U₀) (𝓕 : Set U₀), μ.IsHaarMeasure → IsFundamentalDomain (Γ.subgroupOf U₀) 𝓕 μ → μ 𝓕 = 1 →
      ∀ g, (0 : ℂ) = ∫ u in 𝓕, φ ((u : G) * g) ∂μ) :
    ∀ (μ : Measure U) (𝓕 : Set U), μ.IsHaarMeasure → IsFundamentalDomain (Γ.subgroupOf U) 𝓕 μ → μ 𝓕 = 1 →
      ∀ g, (0 : ℂ) = ∫ u in 𝓕, φ ((u : G) * g) ∂μ := by sorry
