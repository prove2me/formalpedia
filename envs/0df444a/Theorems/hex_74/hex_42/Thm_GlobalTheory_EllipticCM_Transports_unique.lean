-- Prove2me | Theorems.hex_74.hex_42.Thm_GlobalTheory_EllipticCM_Transports_unique
-- name    : GlobalTheory.EllipticCM.Transports.unique
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:58:34.319045+00:00
-- url     : https://prove2.me/theorems/744282ec-89ad-5472-b68e-a49fbddc8a76
-- title:
--   Transports: unique
-- statement:
--   The Transports construction uses the unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsEqOfNatCastMulMem.lean#L442-L482
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsEqOfNatCastMulMem.lean#L442-L482

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_a5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjLattice
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_4f.hex_e3.Thm_GlobalTheory_Published_IsArtinMap_unique
import Theorems.hex_da.hex_be.Thm_GlobalTheory_Published_IsHilbertClassField_unique

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Neutral.B1 GlobalTheory.Idele GlobalTheory.ConjPoint Filter
open scoped nonZeroDivisors IntermediateField Topology
noncomputable section
open GlobalTheory GlobalTheory.EllipticCM
open WeierstrassCurve
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]

theorem GlobalTheory.EllipticCM.Transports.unique {σ : ℂ ≃ₐ[K] ℂ} {t t' : (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ}
    {X : WeierstrassCurve ℂ} [X.IsElliptic] {𝔞 : FractionalIdeal (𝓞 K)⁰ K} {h𝔞 : 𝔞 ≠ 0}
    {ξ : (ℂ ⧸ idealSub 𝔞) ≃+ X.toAffine.Point} (h : Transports σ t h𝔞 ξ)
    (h' : Transports σ t' h𝔞 ξ) :
    ∃ c : Kˣ, t = IsDedekindDomain.FiniteAdeleRing.unitEmbedding (𝓞 K) K c * t' := by sorry
