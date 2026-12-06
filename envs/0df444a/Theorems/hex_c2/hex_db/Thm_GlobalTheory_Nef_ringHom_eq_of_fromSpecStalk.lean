-- Prove2me | Theorems.hex_c2.hex_db.Thm_GlobalTheory_Nef_ringHom_eq_of_fromSpecStalk
-- name    : GlobalTheory.Nef.ringHom_eq_of_fromSpecStalk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:33:27.809596+00:00
-- url     : https://prove2.me/theorems/c2db30c4-e7e5-5401-8bfe-9a2e31904150
-- title:
--   Nef: ring Hom eq of from Spec Stalk
-- statement:
--   The Nef construction uses the ring Hom eq of from Spec Stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalSquaringPathUniqueOfAgreeLowDegrees.lean#L22-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormalSquaringPathUniqueOfAgreeLowDegrees.lean#L22-L26

import Mathlib
import Definitions.hex_06.hex_db.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatPath
import Definitions.hex_f1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingHomPowerSeriesEqOfRescale
import Definitions.hex_9a.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalSectionAtRingPointSpMapCompRestrictStalkStatement
import Definitions.hex_c6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupSchemeSquaringCotangentEqTwoStatement
import Definitions.hex_b9.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGroupSchemeUnitStalkDataStatement
import Definitions.hex_e9.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormalSquaringPathUniqueOfAgreeLowDegrees
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.NeronCurve GlobalTheory.Nef
open GlobalTheory.Twist (resM)
open scoped CategoryTheory.Obj RatFunc
open GlobalTheory GlobalTheory.Nef

theorem GlobalTheory.Nef.ringHom_eq_of_fromSpecStalk {X : Scheme.{0}} (x : X) {B : Type} [CommRing B]
    (f f' : X.presheaf.stalk x →+* B) (h : spMap f ≫ X.fromSpecStalk x = spMap f' ≫ X.fromSpecStalk x) : f = f' := by sorry
