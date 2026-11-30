-- Prove2me | Theorems.hex_b4.hex_cc.Thm_P2M_GlobalTheory_PrimNorm_diff__mul_right_0ce901a6f90a
-- name    : P2M_GlobalTheory_PrimNorm_diff__mul_right_0ce901a6f90a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T04:52:47.290946+00:00
-- url     : https://prove2.me/theorems/b4cc8af2-003b-5af2-a222-eda3d06d7c1b
-- title:
--   P2 M Global Theory Prim Norm diff  mul right 0ce901a6f90a: P2 M Global Theory Prim Norm diff  mul right 0ce901a6f90a
-- statement:
--   The P2 M Global Theory Prim Norm diff  mul right 0ce901a6f90a construction uses the P2 M Global Theory Prim Norm diff  mul right 0ce901a6f90a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsPrimitiveNormalisation.lean#L161-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsPrimitiveNormalisation.lean#L161-L162

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_3a.hex_79.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubicalOfNormalised
import Definitions.hex_9c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_MulPullOfCubeOfSymm
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory GlobalTheory.PrimNorm
open GlobalTheory.MulPull
variable {A U : Type} [CommGroup A] [CommGroup U]
variable {m : A → U}
variable (hc : ∀ x y z, diff₃ m x y z = 1)
include hc

theorem P2M_GlobalTheory_PrimNorm_diff__mul_right_0ce901a6f90a (x y z : A) : diff₂ m x (y * z) = diff₂ m x y * diff₂ m x z := by sorry

alias «GlobalTheory».«PrimNorm».«diff₂_mul_right» := P2M_GlobalTheory_PrimNorm_diff__mul_right_0ce901a6f90a
