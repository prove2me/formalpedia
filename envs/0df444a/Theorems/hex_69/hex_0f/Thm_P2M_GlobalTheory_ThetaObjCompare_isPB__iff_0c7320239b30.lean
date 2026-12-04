-- Prove2me | Theorems.hex_69.hex_0f.Thm_P2M_GlobalTheory_ThetaObjCompare_isPB__iff_0c7320239b30
-- name    : P2M_GlobalTheory_ThetaObjCompare_isPB__iff_0c7320239b30
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:03:41.631148+00:00
-- url     : https://prove2.me/theorems/690ff594-a685-508c-a9cc-37a1480f7527
-- title:
--   P2 M Global Theory Theta Obj Compare is PB  iff 0c7320239b30: P2 M Global Theory Theta Obj Compare is PB  iff 0c7320239b30
-- statement:
--   The P2 M Global Theory Theta Obj Compare is PB  iff 0c7320239b30 construction uses the P2 M Global Theory Theta Obj Compare is PB  iff 0c7320239b30 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NotMemBasicOpenOfGeom.lean#L310-L313
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/NotMemBasicOpenOfGeom.lean#L310-L313

import Mathlib
import Definitions.hex_d1.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_GoodClass
import Definitions.hex_c7.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaCosetLabels
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_18.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaLevelAbelianSchemePullback
import Definitions.hex_5e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaLevelPullbackIdCompCancel
import Definitions.hex_01.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_HasThetaConstantsIffOfThetaLevelPullback
import Definitions.hex_ee.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsThetaConstantsLocallyOnBase
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_7e.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_NotMemBasicOpenOfGeom
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.ZM GlobalTheory.IndefiniteRowSideFullHecke.ThetaCosetLabels
noncomputable section
open GlobalTheory GlobalTheory.ThetaObjCompare
variable {o : Type} [CommRing o] {S S' : Scheme.{0}} {g k : ℕ} {J : Type} {b : TBase o k} {s : S ⟶ Sp o} {s' : S' ⟶ Sp o}
  [NeZero k]

theorem P2M_GlobalTheory_ThetaObjCompare_isPB__iff_0c7320239b30 (t' : TObj g k J b s') (t : TObj g k J b s) (f : S' ⟶ S) :
    IsPB₀ (toTh t') (toTh t) f ↔ f ≫ s = s' ∧ TMap (forgetEnd t') (forgetEnd t) f := by sorry

alias «GlobalTheory».«ThetaObjCompare».«isPB₀_iff» := P2M_GlobalTheory_ThetaObjCompare_isPB__iff_0c7320239b30
