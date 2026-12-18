-- Prove2me | Theorems.hex_a3.hex_fd.Thm_P2M_GlobalTheory_Poinc_Sep_TorsValue_toUnit_left__9d80779e07ad
-- name    : P2M_GlobalTheory_Poinc_Sep_TorsValue_toUnit_left__9d80779e07ad
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T00:16:08.224484+00:00
-- url     : https://prove2.me/theorems/a3fdf871-9db6-5ba0-8a61-a6ada9f80031
-- title:
--   P2 M Global Theory Poinc Sep Tors Value to Unit left  9d80779e07ad: P2 M Global Theory Poinc Sep Tors Value to Unit left  9d80779e07ad
-- statement:
--   The P2 M Global Theory Poinc Sep Tors Value to Unit left  9d80779e07ad construction uses the P2 M Global Theory Poinc Sep Tors Value to Unit left  9d80779e07ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTermsSeparationAlgebraicallyClosed.lean#L118-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaTermsSeparationAlgebraicallyClosed.lean#L118-L119

import Mathlib
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_18.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaConstantsOverAlgClosedExtens
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_1d.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaPtEqUnitMulTh
import Definitions.hex_ff.hex_a9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBLocalC
import Definitions.hex_c7.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTermsSeparationAlgebraicallyClosed
import Theorems.hex_fa.hex_44.Thm_P2M_GlobalTheory_ObjPull_toUnit_left__451ae05f1437
import Theorems.hex_4e.hex_15.Thm_P2M_ReciprocityTheory_ChartRestriction_G_Out_PullGtPf_toUnit_left__942dca687bf8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.Sep GlobalTheory.Poinc.Sep.TorsValue
open GlobalTheory.UT GlobalTheory.UT.SymFrame GlobalTheory.FieldBaseChange GlobalTheory.TorRef
variable {V : Type} [CommRing V] [IsDomain V] {D : DegPre V}

theorem P2M_GlobalTheory_Poinc_Sep_TorsValue_toUnit_left__9d80779e07ad (T : Over (Spec (CommRingCat.of V))) : (toUnit T).left = T.hom := by sorry

alias «GlobalTheory».«Poinc».«Sep».«TorsValue».«toUnit_left'» := P2M_GlobalTheory_Poinc_Sep_TorsValue_toUnit_left__9d80779e07ad
