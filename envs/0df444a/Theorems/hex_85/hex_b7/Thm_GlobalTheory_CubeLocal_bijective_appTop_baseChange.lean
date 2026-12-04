-- Prove2me | Theorems.hex_85.hex_b7.Thm_GlobalTheory_CubeLocal_bijective_appTop_baseChange
-- name    : GlobalTheory.CubeLocal.bijective_appTop_baseChange
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T09:44:50.936156+00:00
-- url     : https://prove2.me/theorems/85b7a515-0021-5975-80b0-bfcaf7f28261
-- title:
--   Cube Local: bijective app Top base Change
-- statement:
--   The Cube Local construction uses the bijective app Top base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/TheoremOfCubeLocallyTwoProjectiveFactors.lean#L159-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/TheoremOfCubeLocallyTwoProjectiveFactors.lean#L159-L168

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
import Theorems.hex_52.hex_6e.Thm_GlobalTheory_UniversalConstants_bijective_appTop_baseChange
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

theorem GlobalTheory.CubeLocal.bijective_appTop_baseChange {k : Type} [Field k] (A : Over (Sp k)) (a : 𝟙_ (Over (Sp k)) ⟶ A)
    (hp : IsProper A.hom) (hi : GeometricallyIntegral A.hom) {R : Type} [CommRing R]
    {t : Spec (CommRingCat.of R) ⟶ Sp k} {W : Scheme.{0}} {m : W ⟶ A.left} {f : W ⟶ Spec (CommRingCat.of R)}
    (H : IsPullback m f A.hom t) (R' : Type) [CommRing R'] (g : R →+* R') (W' : Scheme.{0}) (π : W' ⟶ W)
    (f' : W' ⟶ Spec (CommRingCat.of R')) (H' : IsPullback π f' f (Spec.map (CommRingCat.ofHom g))) :
    Function.Bijective f'.appTop.hom := by sorry
