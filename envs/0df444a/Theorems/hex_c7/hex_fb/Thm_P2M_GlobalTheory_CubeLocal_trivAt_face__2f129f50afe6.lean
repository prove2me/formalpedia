-- Prove2me | Theorems.hex_c7.hex_fb.Thm_P2M_GlobalTheory_CubeLocal_trivAt_face__2f129f50afe6
-- name    : P2M_GlobalTheory_CubeLocal_trivAt_face__2f129f50afe6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:00.279167+00:00
-- url     : https://prove2.me/theorems/c7fb2619-f606-5c83-badf-139d553a5577
-- title:
--   P2 M Global Theory Cube Local triv At face  2f129f50afe6: P2 M Global Theory Cube Local triv At face  2f129f50afe6
-- statement:
--   The P2 M Global Theory Cube Local triv At face  2f129f50afe6 construction uses the P2 M Global Theory Cube Local triv At face  2f129f50afe6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/TheoremOfCubeLocallyTwoProjectiveFactors.lean#L117-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/TheoremOfCubeLocallyTwoProjectiveFactors.lean#L117-L128

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivPullCompIff
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKerIffMinors
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_3f.hex_06.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyPerfectSectionsComplexOfSmoothProj
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_fe.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LineBundleTrivialBasicOpenOfTrivialFibreProductStatement
import Definitions.hex_59.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProjByBaseChange
import Definitions.hex_f9.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BijectiveAppTopBaseChange
import Definitions.hex_1f.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TheoremOfCubeLocallyTwoProjectiveFactors
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw GlobalTheory.AbLaw.CubeGen
noncomputable section
open GlobalTheory GlobalTheory.CubeLocal
variable {S : Scheme.{0}} (X Y Z : Over S)
variable {X Y Z}

theorem P2M_GlobalTheory_CubeLocal_trivAt_face__2f129f50afe6 {y₀ : 𝟙_ (Over S) ⟶ Y} {M : LB (X ⊗ Y ⊗ Z).left}
    (H : Triv (M.pull (lift (fst X Z) (lift (toUnit (X ⊗ Z) ≫ y₀) (snd X Z))).left)) {W : Scheme.{0}}
    (r : W ⟶ (X ⊗ Y ⊗ Z).left) (b : W ⟶ S) (h : r ≫ (snd X (Y ⊗ Z) ≫ fst Y Z).left = b ≫ y₀.left) :
    TrivAt M (fun _ : PUnit => 𝟙 _) (fun _ => 1) r := by sorry

alias «GlobalTheory».«CubeLocal».«trivAt_face₂» := P2M_GlobalTheory_CubeLocal_trivAt_face__2f129f50afe6
