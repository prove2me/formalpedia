-- Prove2me | Theorems.hex_97.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Num_CkTransport_frame_transport
-- name    : GlobalTheory.CompanionTheory.Ar.Num.CkTransport.frame_transport
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T04:07:41.341481+00:00
-- url     : https://prove2.me/theorems/977f9559-a467-580b-aff3-c3f8db300e0e
-- title:
--   Ck Transport: frame transport
-- statement:
--   The Ck Transport construction uses the frame transport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SameGenericLinearEquiv.lean#L59-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SameGenericLinearEquiv.lean#L59-L77

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_20.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleBaseExtension
import Definitions.hex_9b.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleBaseExtensionUnique
import Definitions.hex_c3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparisonStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleChainStatement
import Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagDifferenceStatement
import Definitions.hex_b0.hex_21.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericLinearEquiv
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.CkTransport

theorem GlobalTheory.CompanionTheory.Ar.Num.CkTransport.frame_transport {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
    {K : Type} [Fintype K] {ι : K → Type} (y : (Σ k, ι k) → Ω) {N : ℕ}
    {V : Type} [AddCommGroup V] [Module Ω V] {V₁ : Type} [AddCommGroup V₁] [Module Ω V₁]
    (e : V ≃ₗ[Ω] V₁) (E : ChartBundle O (segreVec y) N V) (F : ChartBundle O (segreVec y) N V₁)
    (h : ∀ s, segreVec y s ≠ 0 → ∀ v, e v ∈ F.lat s ↔ v ∈ E.lat s)
    (w : Module.Basis (Fin N) Ω V) (b : Fin N → K → ℤ) (hw : IsFlagFrame y E w b) :
    IsFlagFrame y F (w.map e) b := by sorry
