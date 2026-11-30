-- Prove2me | Theorems.hex_a8.hex_a0.Thm_GlobalTheory_EllipticCM_exists_uniformised
-- name    : GlobalTheory.EllipticCM.exists_uniformised
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:27:53.885149+00:00
-- url     : https://prove2.me/theorems/a8a02fae-855b-5c84-8819-e470b455c393
-- title:
--   Elliptic CM: exists uniformised
-- statement:
--   The Elliptic CM construction uses the exists uniformised property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsEqOfNatCastMulMem.lean#L304-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/ExistsEqOfNatCastMulMem.lean#L304-L321

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_a5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjLattice
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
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

theorem GlobalTheory.EllipticCM.exists_uniformised [IsTotallyComplex K] (h2 : Module.finrank ℚ K = 2)
    {𝔞 : FractionalIdeal (𝓞 K)⁰ K} (h𝔞 : 𝔞 ≠ 0) :
    ∃ (L : PeriodPair) (ξ : (ℂ ⧸ idealSub 𝔞) ≃+ (latticeCurve L).toAffine.Point),
      (∀ z, z ∈ idealSub 𝔞 ↔ z ∈ L.lattice) ∧ IsAnalyticIso ξ ∧
        ∀ z : ℂ, ξ z = latticePoint L z := by sorry
