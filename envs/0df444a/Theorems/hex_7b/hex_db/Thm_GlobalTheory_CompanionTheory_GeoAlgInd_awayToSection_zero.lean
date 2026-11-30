-- Prove2me | Theorems.hex_7b.hex_db.Thm_GlobalTheory_CompanionTheory_GeoAlgInd_awayToSection_zero
-- name    : GlobalTheory.CompanionTheory.GeoAlgInd.awayToSection_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:52:58.697219+00:00
-- url     : https://prove2.me/theorems/7bdb5a55-69a6-5e08-bfd4-23a1701d1a2c
-- title:
--   Geo Alg Ind: away To Section zero
-- statement:
--   The Geo Alg Ind construction uses the away To Section zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraicallyIndependentCoords.lean#L90-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AlgebraicallyIndependentCoords.lean#L90-L99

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

theorem GlobalTheory.CompanionTheory.GeoAlgInd.awayToSection_zero {f : A} {m : ℕ} (hf : f ∈ 𝒜 m) (z : 𝒜 0) :
    Proj.awayToSection 𝒜 f (HomogeneousLocalization.fromZeroRingHom 𝒜 _ z) =
      (Proj 𝒜).presheaf.map (homOfLE le_top).op
        ((Proj.toSpecZero 𝒜).appTop ((Scheme.ΓSpecIso _).inv z)) := by sorry
