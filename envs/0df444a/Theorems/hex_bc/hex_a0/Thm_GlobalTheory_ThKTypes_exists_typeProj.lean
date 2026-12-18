-- Prove2me | Theorems.hex_bc.hex_a0.Thm_GlobalTheory_ThKTypes_exists_typeProj
-- name    : GlobalTheory.ThKTypes.exists_typeProj
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T05:03:46.683848+00:00
-- url     : https://prove2.me/theorems/bca0b153-14e5-56e4-8d81-49ba9decce31
-- title:
--   Th KTypes: exists type Proj
-- statement:
--   The Th KTypes construction uses the exists type Proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedThetaDescentRegular.lean#L17-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedThetaDescentRegular.lean#L17-L106

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_00.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOfMemSpanImage
import Definitions.hex_79.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedPairThetaExistsDataStatement
import Definitions.hex_b6.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanLevelSubgroupClosedMulStatement
import Definitions.hex_d3.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KFiniteVectorsFiniteMatrixCoeffStatement
import Definitions.hex_40.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalInvarianceStatement
import Definitions.hex_92.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedTripleLocalEquivarianceStatement
import Definitions.hex_93.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedThetaDescentRegular
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.ThKTypes
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK

theorem GlobalTheory.ThKTypes.exists_typeProj : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field
    E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B
    : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G
    : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X
    : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om
    : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om'
    : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W) (R
    : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.RealMaps F a a') (Rf
    : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.FinMaps F a a'), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched B G X om om' R Rf → ∀ (μ
    : MeasureTheory.Measure (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ
    G.W.J)) (𝓕 : Set (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ
    G.W.J)), μ.IsHaarMeasure → MeasureTheory.IsFundamentalDomain (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.ratU
    σ G.W.J) 𝓕 μ → ∀ Φ : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁), ∃ (m : ℕ) (τ
    : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UA σ G.W.J → (EuclideanSpace ℂ (Fin
    m) →L[ℂ] EuclideanSpace ℂ (Fin
    m))), GlobalTheory.ThKAdm.IsKRep B τ ∧ ∃ P : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ
    B.τ₁) →ₗ[ℂ] ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁), P Φ = Φ ∧ (∀ Ψ, P (P
    Ψ) = P Ψ) ∧ (∀ Ψ Ψ' : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ
    B.τ₁), ∫ x in 𝓕, G.M'.I om' ((P Ψ : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁))
    : GlobalTheory.ThK.Fn F a' (a + a')) x * starRingEnd ℂ (G.M'.I om' ((Ψ'
    : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁)) : GlobalTheory.ThK.Fn F a' (a + a'))
    x) ∂μ = ∫ x in 𝓕, G.M'.I om' ((Ψ : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁))
    : GlobalTheory.ThK.Fn F a' (a + a')) x * starRingEnd ℂ (G.M'.I om' ((P Ψ'
    : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁)) : GlobalTheory.ThK.Fn F a' (a + a'))
    x) ∂μ) ∧ (∀ N : Submodule ℂ (GlobalTheory.ThK.Fn F a' (a +
    a')), GlobalTheory.ThetaFac.WStable B om' (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ
    B.τ₁) N → N ≤ (GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ
    B.τ₁) → ∀ Ψ : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁), ((Ψ
    : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁)) : GlobalTheory.ThK.Fn F a' (a +
    a')) ∈ N → ((P Ψ : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁))
    : GlobalTheory.ThK.Fn F a' (a + a')) ∈ N) ∧ (∀ Ψ : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So
    B.ψ B.τ₁), GlobalTheory.ThKAdm.HasTypes B om' τ ((P Ψ : ↥(GlobalTheory.ThK.PolData B G.M' ⊓
    G.M'.So B.ψ B.τ₁)) : GlobalTheory.ThK.Fn F a' (a +
    a'))) ∧ (∀ l ∈ GlobalTheory.ThKAdm.FinPt σ G.W, ∀ Ψ : ↥(GlobalTheory.ThK.PolData B G.M' ⊓
    G.M'.So B.ψ B.τ₁), om' (1, l) ((Ψ : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁))
    : GlobalTheory.ThK.Fn F a' (a + a')) = ((Ψ : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ
    B.τ₁)) : GlobalTheory.ThK.Fn F a' (a + a')) → om' (1, l) ((P Ψ : ↥(GlobalTheory.ThK.PolData B
    G.M' ⊓ G.M'.So B.ψ B.τ₁)) : GlobalTheory.ThK.Fn F a' (a + a')) = ((P Ψ
    : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁)) : GlobalTheory.ThK.Fn F a' (a +
    a'))) ∧ (∀ T : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ
    B.τ₁) →ₗ[ℂ] ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ
    B.τ₁), (∀ k ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.KInf σ G.W B.emb, ∀ Ψ Ψ' : ↥(GlobalTheory.ThK.PolData
    B G.M' ⊓ G.M'.So B.ψ B.τ₁), ((Ψ' : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁))
    : GlobalTheory.ThK.Fn F a' (a + a')) = om' (1, k) ((Ψ : ↥(GlobalTheory.ThK.PolData B G.M' ⊓
    G.M'.So B.ψ B.τ₁)) : GlobalTheory.ThK.Fn F a' (a + a')) → ((T Ψ' : ↥(GlobalTheory.ThK.PolData B
    G.M' ⊓ G.M'.So B.ψ B.τ₁)) : GlobalTheory.ThK.Fn F a' (a + a')) = om' (1, k) ((T Ψ
    : ↥(GlobalTheory.ThK.PolData B G.M' ⊓ G.M'.So B.ψ B.τ₁)) : GlobalTheory.ThK.Fn F a' (a +
    a'))) → ∀ Ψ, P (T Ψ) = T (P Ψ)) := by sorry
