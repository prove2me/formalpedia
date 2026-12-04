-- Prove2me | Theorems.hex_6b.hex_90.Thm_GlobalTheory_Ex_OneGen_exists_prime
-- name    : GlobalTheory.Ex.OneGen.exists_prime
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T08:30:17.694704+00:00
-- url     : https://prove2.me/theorems/6b902b7b-e7f1-5754-b815-d94b61186a8a
-- title:
--   One Gen: exists prime
-- statement:
--   The One Gen construction uses the exists prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSinglePolarisationGeneratorAllTraits.lean#L132-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsSinglePolarisationGeneratorAllTraits.lean#L132-L141

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidificationPullbackCompatibleIso
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalBasisAlong
import Definitions.hex_70.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExtendedArcUAdicUniformisationOfArcData
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniversalSectionBasisPolarisedFibreStatement
import Definitions.hex_4a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNzOfPolAtStatement
import Definitions.hex_ed.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyUniformisationTraitInAbelianLocusStatement
import Definitions.hex_20.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeneratingSectionFiniteExtNormalDomainIsBasisStatement
import Definitions.hex_42.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteNormalAdjoinAlgebraicStatement
import Definitions.hex_37.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationOverFiniteDvrExtensionStatement
import Definitions.hex_78.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaConstantsOverAlgClosedExtensStatement
import Definitions.hex_59.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsAtUniformisedTraitStatement
import Definitions.hex_ad.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSinglePolarisationGeneratorAllTraits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.ThetaPtMove GlobalTheory.ConstFam
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.OneGen

theorem GlobalTheory.Ex.OneGen.exists_prime {O : Type} [CommRing O] [IsDomain O] {ϖ : O} (h : GlobalTheory.LN.ArcBase O ϖ) :
    ∃ n : ℕ, n.Prime ∧ Odd n ∧ IsUnit (n : O) := by sorry
