-- Prove2me | Theorems.hex_62.hex_1f.Thm_GlobalTheory_GenericKTriv_tangent_pow
-- name    : GlobalTheory.GenericKTriv.tangent_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:45:11.745922+00:00
-- url     : https://prove2.me/theorems/621fd0af-c8a9-5379-8e28-2a46d79e5b1c
-- title:
--   Generic KTriv: tangent pow
-- statement:
--   The Generic KTriv construction uses the tangent pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PushHomBijective.lean#L146-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/PushHomBijective.lean#L146-L159

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_dd.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_SiegelPullbackTransfer_AdelicGL2ExtOfLocalComponents
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_b3.hex_53.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PowEqScaleAndExistsUniqueTorsion
import Definitions.hex_d2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubeProjectiveAbelianSchemeAffineBaseStatement
import Definitions.hex_c7.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubicalStrOfTrivTheta
import Definitions.hex_c2.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteFlatSurjectiveMulByNAbelianSchemeStatement
import Definitions.hex_99.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RatioTranslate
import Definitions.hex_b1.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubWeilPerfectOfGenericStatement
import Definitions.hex_1c.hex_36.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FiniteSections
import Definitions.hex_81.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_KTrivOfGeometricPointsAndTangentsStatement
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_36.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubWeilOfGen
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_d9.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_KrullDimLEAndIsLocalRingQuotientPow
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_7d.hex_15.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushHomBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Pdiv GlobalTheory.AbLaw
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GenericKTriv

theorem GlobalTheory.GenericKTriv.tangent_pow {O k : Type} [CommRing O] [CommRing k] [Algebra O k] (A : Over (Sp O)) [GrpObj A] {p : ℕ}
    (hp : (p : k) = 0) (x : specO O (DualNumber k) ⟶ A) (hx : ptMap (TrivSqZeroExt.fstHom O k k) ≫ x = 1) :
    x ^ p = 1 := by sorry
