-- Prove2me | Theorems.hex_d1.hex_7d.Thm_P2M_GlobalTheory_ThetaDvr_Scale_powFrame_one__7e0770125408
-- name    : P2M_GlobalTheory_ThetaDvr_Scale_powFrame_one__7e0770125408
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:42:44.843578+00:00
-- url     : https://prove2.me/theorems/d17d947b-3378-5458-9895-01c927b01769
-- title:
--   P2 M Global Theory Theta Dvr Scale pow Frame one  7e0770125408: P2 M Global Theory Theta Dvr Scale pow Frame one  7e0770125408
-- statement:
--   The P2 M Global Theory Theta Dvr Scale pow Frame one  7e0770125408 construction uses the P2 M Global Theory Theta Dvr Scale pow Frame one  7e0770125408 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowFrameOne.lean#L28-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PowFrameOne.lean#L28-L31

import Mathlib
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_8c.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulOfValLe
import Definitions.hex_4d.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRootStalk
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_12.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPrimGenerator
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_03.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowFrameOne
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH
open scoped CategoryTheory.Obj
open Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ThetaDvr GlobalTheory.ThetaDvr.Scale
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR GlobalTheory.TorusExt GlobalTheory.ZH.TestVal

theorem P2M_GlobalTheory_ThetaDvr_Scale_powFrame_one__7e0770125408 {B : Scheme.{0}} {A T : Over B} {L : LB A.left} (x : T ⟶ A)
    (τ : LB.Gen (LB.LinComb L (Y := T.left) (K := Fin 1) (fun _ => x.left) (fun _ => 1))) :
    powFrame A L x τ 1 = τ := by sorry

alias «GlobalTheory».«ThetaDvr».«Scale».«powFrame_one'» := P2M_GlobalTheory_ThetaDvr_Scale_powFrame_one__7e0770125408
