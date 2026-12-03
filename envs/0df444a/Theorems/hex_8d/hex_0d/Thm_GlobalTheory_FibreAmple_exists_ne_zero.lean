-- Prove2me | Theorems.hex_8d.hex_0d.Thm_GlobalTheory_FibreAmple_exists_ne_zero
-- name    : GlobalTheory.FibreAmple.exists_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T08:13:04.724798+00:00
-- url     : https://prove2.me/theorems/8d0d36cf-7f15-591e-a323-66ea23763808
-- title:
--   Fibre Ample: exists ne zero
-- statement:
--   The Fibre Ample construction uses the exists ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/RelAmpleOfFibres.lean#L59-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/RelAmpleOfFibres.lean#L59-L67

import Mathlib
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_77.hex_0c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PlaceDivisors_AlWellDefSt
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_e5.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ForallGeometricallyIntegralOfSmoothOfGeometrical
import Definitions.hex_90.hex_94.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsKerIffMinors
import Definitions.hex_de.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivPullCompIff
import Definitions.hex_72.hex_df.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeDescendsAlongEtaleIsogeny
import Definitions.hex_32.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_VeryAmpleByPwOfAffineLoci
import Definitions.hex_ba.hex_09.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleIffVeryAmpleBy
import Definitions.hex_d2.hex_10.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TheoremOfCubeProjectiveAbelianSchemeAffineBaseStatement
import Definitions.hex_bd.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSmulSecNonzeroOnSpecialFibreStatement
import Definitions.hex_7d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GeneratorExtendsFromGenericFibreValuationRingStatement
import Definitions.hex_35.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSectionsGenerateSquareBundleStatement
import Definitions.hex_f3.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAffineOpenNonzeroLocusOfFibrewiseAmpleStatement
import Definitions.hex_3f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfFibres
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open GlobalTheory GlobalTheory.FibreAmple

theorem GlobalTheory.FibreAmple.exists_ne_zero {X : Scheme.{0}} [Nonempty X] {N : LB X} {I : Type} (s : I → LB.Sec N)
    (h : ⨆ i, Out.nonzeroLocus (s i) = ⊤) : ∃ (σ : LB.Sec N) (k : N.ι), σ.f k ≠ 0 := by sorry
