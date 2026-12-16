-- Prove2me | Theorems.hex_b0.hex_87.Thm_P2M_GlobalTheory_UMin_PrimTrait_spMap_id__b047218a2014
-- name    : P2M_GlobalTheory_UMin_PrimTrait_spMap_id__b047218a2014
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:52:01.831427+00:00
-- url     : https://prove2.me/theorems/b087ad50-c711-5cf2-9d9c-5f401b5c2211
-- title:
--   P2 M Global Theory UMin Prim Trait sp Map id  b047218a2014: P2 M Global Theory UMin Prim Trait sp Map id  b047218a2014
-- statement:
--   The P2 M Global Theory UMin Prim Trait sp Map id  b047218a2014 construction uses the P2 M Global Theory UMin Prim Trait sp Map id  b047218a2014 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsPrimitiveAtUniformisedTrait.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsPrimitiveAtUniformisedTrait.lean#L27-L28

import Mathlib
import Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SymTupOne
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
import Definitions.hex_80.hex_22.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MinSt2
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaConstantListAlgClosedStatement
import Definitions.hex_89.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsThetaConstantListOfFibrePullbackFieldExtensionStatement
import Definitions.hex_ec.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantUniqueAndLinearInSectionStatement
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsAtUniformisedTrait
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatements
import Definitions.hex_89.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ThValAtAndNotIsThValue
import Definitions.hex_5d.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValExt
import Definitions.hex_86.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralElemOfValNonnegOverCompleteDVRStatement
import Definitions.hex_3d.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarisedGenericFibreUniformisedTraitStatement
import Definitions.hex_23.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsPrimitiveAtUniformisedTrait
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_2b.hex_8f.Thm_P2M_GlobalTheory_Frames_ChgOf_spMap_id__05da0a6ac2da
import Theorems.hex_01.hex_2d.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_id__b5c209050a05
import Theorems.hex_a6.hex_2e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_id__02584de24f07
import Theorems.hex_f9.hex_bb.Thm_P2M_GlobalTheory_LevActs_spMap_id__aabab4003479
import Theorems.hex_8b.hex_5b.Thm_P2M_GlobalTheory_LevelCover_spMap_id__a96cf4ec904c
import Theorems.hex_fb.hex_e7.Thm_P2M_GlobalTheory_LevelFibre_spMap_id__1667273981db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZM GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.UPoinc GlobalTheory.Ex.OneGen
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.UMin GlobalTheory.UMin.PrimTrait

theorem P2M_GlobalTheory_UMin_PrimTrait_spMap_id__b047218a2014 (R : Type) [CommRing R] : spMap (RingHom.id R) = 𝟙 _ := by sorry

alias «GlobalTheory».«UMin».«PrimTrait».«spMap_id'» := P2M_GlobalTheory_UMin_PrimTrait_spMap_id__b047218a2014
