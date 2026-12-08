-- Prove2me | Theorems.hex_75.hex_a0.Thm_GlobalTheory_ThK_CuspTransfer_setIntegral_eq_zero_of_semi
-- name    : GlobalTheory.ThK.CuspTransfer.setIntegral_eq_zero_of_semi
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:10:43.501375+00:00
-- url     : https://prove2.me/theorems/75a0f57f-8294-5467-95b1-4188372566f4
-- title:
--   Cusp Transfer: set Integral eq zero of semi
-- statement:
--   The Cusp Transfer construction uses the set Integral eq zero of semi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneConstantTermFormula.lean#L69-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneConstantTermFormula.lean#L69-L128

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_9e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EqSemiMeasOfCovolOne
import Definitions.hex_42.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocompactStandardParabolicUnipotentRadicalWittFrStatement
import Definitions.hex_1e.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardParabolicUnipotentMono
import Definitions.hex_3b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentRadicalEqLeviMulUnipotentStatement
import Definitions.hex_5e.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneComplementFirst
import Definitions.hex_8d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalFundamentalDomainStatement
import Definitions.hex_be.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneUnipotentDecompositionStatement
import Definitions.hex_18.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneLeviDecompositionStatement
import Definitions.hex_ae.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientMeasureSemidirectClosedSubgroup
import Definitions.hex_c6.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneConstantTermFormula
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CuspTransfer
open GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.GLTwo

theorem GlobalTheory.ThK.CuspTransfer.setIntegral_eq_zero_of_semi {G H : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (N R : Subgroup G) (s : H →* G) (hN : IsClosed (N : Set G)) (hRc : IsClosed (R : Set G)) (hs : Continuous s)
    (hnorm : ∀ n ∈ N, ∀ h, s h * n * (s h)⁻¹ ∈ N) (hR : N ⊔ s.range = R) (hRdec : ∀ z ∈ R, ∃ x ∈ N, ∃ h : H, z = x * s h)
    (hp : ∃ p : R → H, Continuous p ∧ ∀ (h : H) (n : N) (hm : n.1 * s h ∈ R), p ⟨n.1 * s h, hm⟩ = h)
    (Γ : Subgroup G) [Countable Γ] (Λ : Subgroup H) [Countable Λ] (hrat : ∀ n ∈ N, ∀ h, n * s h ∈ Γ ↔ n ∈ Γ ∧ h ∈ Λ)
    (K : Set H) (hK : IsCompact K) (hcov : ∀ h, ∃ δ ∈ Λ, δ * h ∈ K)
    (μ₁ : Measure H) [μ₁.IsHaarMeasure] (𝓕₁ : Set H) (h𝓕₁ : IsFundamentalDomain Λ 𝓕₁ μ₁) (h𝓕₁1 : μ₁ 𝓕₁ = 1)
    (ν : Measure N) [ν.IsHaarMeasure] (𝓐 : Set N) (h𝓐 : IsFundamentalDomain (Γ.subgroupOf N) 𝓐 ν) (h𝓐1 : ν 𝓐 = 1)
    (φ : G → ℂ) (hφc : Continuous φ) {d : ℕ} (f : Fin d → H → ℂ) (c : ℂ) (b : Fin d → ℂ) (hfc : ∀ i, Continuous (f i))
    (hf : ∀ i, ∀ δ ∈ Λ, ∀ h, f i (δ * h) = f i h) (hf0 : ∀ i, ∫ h in 𝓕₁, f i h ∂μ₁ = 0)
    (hval : ∀ x ∈ N, ∀ h, φ (x * s h) = c * ∑ i, f i h * b i)
    (μ : Measure R) [μ.IsHaarMeasure] (𝓕 : Set R) (h𝓕 : IsFundamentalDomain (Γ.subgroupOf R) 𝓕 μ) :
    ∫ x in 𝓕, φ x ∂μ = 0 := by sorry
