-- Prove2me | Theorems.hex_9b.hex_2e.Thm_P2M_GlobalTheory_CompanionTheory_GeoAlgInd___appTop_toZero_395b8f866a55
-- name    : P2M_GlobalTheory_CompanionTheory_GeoAlgInd___appTop_toZero_395b8f866a55
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:53:42.925387+00:00
-- url     : https://prove2.me/theorems/9b2ed0a4-651f-57f6-83e2-cd6b6a84d1ef
-- title:
--   P2 M Global Theory Companion Theory Geo Alg Ind   app Top to Zero 395b8f866a55: P2 M Global Theory Companion Theory Geo Alg Ind   app Top to Zero 395b8f866a55
-- statement:
--   The P2 M Global Theory Companion Theory Geo Alg Ind   app Top to Zero 395b8f866a55 construction uses the P2 M Global Theory Companion Theory Geo Alg Ind   app Top to Zero 395b8f866a55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraicallyIndependentCoords.lean#L64-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraicallyIndependentCoords.lean#L64-L79

import Mathlib
import Definitions.hex_a3.hex_8e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_GeoDefs
import Definitions.hex_0d.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHomogeneousIdealOfEvalZero
import Definitions.hex_12.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraicallyIndependentCoords
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor CrystallineSemistableComparison.Pb
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoAlgInd
open MvPolynomial
variable {A σ : Type} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ) [GradedRing 𝒜]

theorem P2M_GlobalTheory_CompanionTheory_GeoAlgInd___appTop_toZero_395b8f866a55 (z : 𝒜 0) :
    (Proj.basicOpen 𝒜 1).ι.appTop ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso _).inv z)) =
      (Proj.basicOpen 𝒜 1).topIso.inv
        (Proj.awayToSection 𝒜 1 (HomogeneousLocalization.fromZeroRingHom 𝒜 _ z)) := by sorry

alias «GlobalTheory».«CompanionTheory».«GeoAlgInd».«ι_appTop_toZero» := P2M_GlobalTheory_CompanionTheory_GeoAlgInd___appTop_toZero_395b8f866a55
