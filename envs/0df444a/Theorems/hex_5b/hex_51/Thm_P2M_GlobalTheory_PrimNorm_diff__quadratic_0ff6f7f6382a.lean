-- Prove2me | Theorems.hex_5b.hex_51.Thm_P2M_GlobalTheory_PrimNorm_diff__quadratic_0ff6f7f6382a
-- name    : P2M_GlobalTheory_PrimNorm_diff__quadratic_0ff6f7f6382a
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:20:26.766336+00:00
-- url     : https://prove2.me/theorems/5b51d705-5f46-5f44-aab7-f49824afbccb
-- title:
--   P2 M Global Theory Prim Norm diff  quadratic 0ff6f7f6382a: P2 M Global Theory Prim Norm diff  quadratic 0ff6f7f6382a
-- statement:
--   The P2 M Global Theory Prim Norm diff  quadratic 0ff6f7f6382a construction uses the P2 M Global Theory Prim Norm diff  quadratic 0ff6f7f6382a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsPrimitiveNormalisation.lean#L172-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsPrimitiveNormalisation.lean#L172-L183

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

theorem P2M_GlobalTheory_PrimNorm_diff__quadratic_0ff6f7f6382a (w w' : A →* A) (hw : ∀ y, w y * w' y = y)
    (ha : ∀ x y, diff₂ m (w x) y = diff₂ m x (w' y)) (x y : A) :
    diff₂ (fun x => diff₂ m x (w x)) x y = diff₂ m x y := by sorry

alias «GlobalTheory».«PrimNorm».«diff₂_quadratic» := P2M_GlobalTheory_PrimNorm_diff__quadratic_0ff6f7f6382a
