-- Prove2me | Theorems.hex_49.hex_8f.Thm_GlobalTheory_SimilDet_gs_cst
-- name    : GlobalTheory.SimilDet.gs_cst
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:20:29.053987+00:00
-- url     : https://prove2.me/theorems/498f3a1e-c593-5777-a044-eb6f190df462
-- title:
--   Simil Det: gs cst
-- statement:
--   The Simil Det construction uses the gs cst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsSquareDeterminantComparisonIsAlgClosed.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ExistsSquareDeterminantComparisonIsAlgClosed.lean#L63-L65

import Mathlib
import Definitions.hex_15.hex_94.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsGenSimilitudePull
import Definitions.hex_0f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsEnumKerTransposeSimilitudePointsStatement
import Definitions.hex_f3.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisedIsoPullbackMulByMStatement
import Definitions.hex_45.hex_60.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalisingUnitSimilitudeOriginStatement
import Definitions.hex_0a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_BoxProductsBasisSpanPowObjSectionsStatement
import Definitions.hex_54.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSectionBoxProductDivGeneratorStatement
import Definitions.hex_20.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsPointThetaPullbacksIsUnitStatement
import Definitions.hex_fc.hex_db.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_EqOfSimilitudeIsoQuotientKernelInvariantStatement
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_ce.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_IsSquareDeterminantComparison
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_33.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsSquareDeterminantComparisonIsAlgClosed
import Theorems.hex_65.hex_05.Thm_GlobalTheory_BoxSpan_gs_cst
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_b0.hex_1c.Thm_GlobalTheory_SimilUnit_IsVal_inv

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
open GlobalTheory GlobalTheory.SimilDet

theorem GlobalTheory.SimilDet.gs_cst {R : Type} [CommRing R] {Y Z : Scheme.{0}} (f : Y ⟶ Sp R) (r : Z ⟶ Y) (z : Z) (a : R) :
    gs r z ⊤ (cst f ⊤ a) = gs (r ≫ f) z ⊤ ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom a) := by sorry
