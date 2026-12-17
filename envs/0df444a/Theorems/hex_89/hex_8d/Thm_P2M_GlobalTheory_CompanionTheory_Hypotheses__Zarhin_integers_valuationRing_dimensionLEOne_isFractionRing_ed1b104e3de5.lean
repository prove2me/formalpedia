-- Prove2me | Theorems.hex_89.hex_8d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_integers_valuationRing_dimensionLEOne_isFractionRing_ed1b104e3de5
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_integers_valuationRing_dimensionLEOne_isFractionRing_ed1b104e3de5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:13:42.926055+00:00
-- url     : https://prove2.me/theorems/898ded91-8263-5837-bdcd-a1de77d8155d
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Zarhin integers valuation Ring dimension LEOne is Fraction Ring ed1b104e3de5: P2 M Global Theory Companion Theory Hypotheses  Zarhin integers valuation
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Zarhin integers valuation Ring dimension LEOne is Fraction Ring ed1b104e3de5 construction uses the P2 M Global Theory Companion Theory Hypotheses  Zarhin integers valuation Ring dimension LEOne is Fraction Ring ed1b104e3de5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValuationIntegersRankOne.lean#L23-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ValuationIntegersRankOne.lean#L23-L63

import Mathlib
import Definitions.hex_7b.hex_09.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_IsPolarisationOfRelAmple
import Definitions.hex_81.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NearIsIsoOfIsProperOfFinitePresentation
import Definitions.hex_3f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfFibres
import Definitions.hex_1e.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRing
import Definitions.hex_c7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibre
import Definitions.hex_5a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelExtensionOverDvr
import Definitions.hex_3e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymTranslate
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_5b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_StrictModelTranslatesTwistCompatible
import Definitions.hex_58.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_RigidifiedSymDescendToSubring
import Definitions.hex_a9.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationIntegersRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj CategoryTheory.MonObj
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase (IsPrincipalPol sqToBase)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.Zarhin

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_integers_valuationRing_dimensionLEOne_isFractionRing_ed1b104e3de5 :
    ∀ (C : Type) [Field C] [IsAlgClosed C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R →
    ∃ (_ : IsDomain R), ValuationRing R ∧ Ring.DimensionLEOne R ∧ IsFractionRing R C := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«Zarhin».«integers_valuationRing_dimensionLEOne_isFractionRing» := P2M_GlobalTheory_CompanionTheory_Hypotheses__Zarhin_integers_valuationRing_dimensionLEOne_isFractionRing_ed1b104e3de5
