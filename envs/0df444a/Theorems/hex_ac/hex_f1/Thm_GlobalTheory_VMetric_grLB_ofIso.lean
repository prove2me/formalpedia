-- Prove2me | Theorems.hex_ac.hex_f1.Thm_GlobalTheory_VMetric_grLB_ofIso
-- name    : GlobalTheory.VMetric.grLB_ofIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:04:09.02305+00:00
-- url     : https://prove2.me/theorems/acf145fe-1181-5d9c-bc38-ecb793440064
-- title:
--   VMetric: gr LB of Iso
-- statement:
--   The VMetric construction uses the gr LB of Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBcFiniteOfIso.lean#L30-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBcFiniteOfIso.lean#L30-L41

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Theorems.hex_2f.hex_45.Thm_GlobalTheory_WeightFamily_Reading_Isometric_ofIso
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.VMetric
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} {E E' : X.Modules} {r : ℕ}
  {h : VMetric p E r} {h' : VMetric p E' r} {φ : E ≅ E'}

theorem GlobalTheory.VMetric.grLB_ofIso (hφ : h.IsIsometry h' φ) (H : h.IsCInf) (H' : h'.IsCInf) (fl : Vert.Flag E r)
    (i : Fin r) : grLB (fl.ofIso φ) i H' = grLB fl i H := by sorry
