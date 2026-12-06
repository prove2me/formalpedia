-- Prove2me | Theorems.hex_97.hex_2a.Thm_GlobalTheory_T_generic_point_pullback_residue_field
-- name    : GlobalTheory.T.generic_point_pullback_residue_field
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:20:11.249568+00:00
-- url     : https://prove2.me/theorems/972a305b-4b72-5d97-9225-3c055517f7af
-- title:
--   T: generic point pullback residue field
-- statement:
--   The T construction uses the generic point pullback residue field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointPullbackResidueFieldStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericPointPullbackResidueFieldStatement.lean#L6-L7

import Mathlib
import Definitions.hex_97.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPullbackResidueField
import Mathlib
import Definitions.hex_98.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPointPullbackResidueFieldStatement
import Theorems.hex_4f.hex_62.Thm_GlobalTheory_FibreFlat_FlatOver_tensor
import Theorems.hex_44.hex_65.Thm_GlobalTheory_IsAmpleLB_tensor
import Theorems.hex_1c.hex_94.Thm_GlobalTheory_IsQuasiRegularSeq_tensor
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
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
open CategoryTheory AlgebraicGeometry
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.generic_point_pullback_residue_field : (∀ (R : CommRingCat.{0}) (q : Spec R), (∀ q' : Spec R, q' = q) → IsField ((Spec R).presheaf.stalk q) → IsField R) → ∀ {X Y S : Scheme.{0}} (f : X ⟶ S) (g : Y ⟶ S) [IsIntegral (Limits.pullback f g)], IsPreimmersion (Scheme.Pullback.Triplet.ofPoint (genericPoint (Limits.pullback f g : Scheme.{0}))).SpecTensorTo → g.residueDegree (Limits.pullback.snd f g (genericPoint (Limits.pullback f g : Scheme.{0}))) ≠ 0 → IsField (Scheme.Pullback.Triplet.ofPoint (genericPoint (Limits.pullback f g : Scheme.{0}))).tensor := by sorry
