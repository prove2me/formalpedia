-- Prove2me | Theorems.hex_6e.hex_34.Thm_GlobalTheory_KeyKa_GenericZeros_exists_translate
-- name    : GlobalTheory.KeyKa.GenericZeros.exists_translate
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:44:37.913164+00:00
-- url     : https://prove2.me/theorems/6e349f86-55e8-512f-bd9a-e5158faae992
-- title:
--   Generic Zeros: exists translate
-- statement:
--   The Generic Zeros construction uses the exists translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/GenericSectionsMeetTransversally.lean#L87-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/GenericSectionsMeetTransversally.lean#L87-L130

import Mathlib
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_ac.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BasisPowerSectionsLocalBaseChange
import Definitions.hex_57.hex_78.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_MemNonzeroLocusVia
import Definitions.hex_fe.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_SectionsSeparatePointsAndTangents
import Definitions.hex_2d.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DetNeZeroOfGenericLinearFormsVanish
import Definitions.hex_3c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_FiniteOfIsClosedSingleton
import Definitions.hex_5c.hex_52.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrdegEqOfLocallyIsStandardSmoothOfRelativeDimens
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_GenericSectionsMeetTransversally
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyKa
noncomputable section
open GlobalTheory GlobalTheory.KeyKa GlobalTheory.KeyKa.GenericZeros
open EtBaseChange

theorem GlobalTheory.KeyKa.GenericZeros.exists_translate {k F K : Type} [CommRing k] [CommRing F] [CommRing K] (a : k →+* F) (e : F →+* K)
    {G : Over (Sp k)} [GrpObj G] {G' : Over (Sp K)} [GrpObj G'] {φ : G'.left ⟶ G.left}
    (h : IsGrpPullback G' G (spMap (e.comp a)) φ) (E : DualNumber k →+* DualNumber K)
    (h₁ : ∀ r, E (algebraMap k _ r) = algebraMap K _ (e (a r))) (h₂ : E DualNumber.eps = DualNumber.eps)
    (z' : 𝟙_ (Over (Sp K)) ⟶ G') (q : Sp F ⟶ G.left) (hq : q ≫ G.hom = spMap a) (hz : spMap e ≫ q = z'.left ≫ φ)
    (v : epsR k ⟶ G) (v' : epsR K ⟶ G') (hv : v'.left ≫ φ = spMap E ≫ v.left) :
    ∃ r : Sp (DualNumber F) ⟶ G.left,
      ((toUnit (epsR K) ≫ z') * v').left ≫ φ = spMap (Chart.dualMapR e) ≫ r := by sorry
