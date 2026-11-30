-- Prove2me | Theorems.hex_89.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_proof_fb4c1fd0593c
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_proof_fb4c1fd0593c
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T12:22:10.561547+00:00
-- url     : https://prove2.me/theorems/89f2f690-b975-5244-8b52-b408c7326963
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Cut Restr Len Exact proof fb4c1fd0593c: P2 M Ground Theory Heights  Heights Kleiman Cut Restr Len Exact proof fb4c1fd0593c
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Cut Restr Len Exact proof fb4c1fd0593c construction uses the P2 M Ground Theory Heights  Heights Kleiman Cut Restr Len Exact proof fb4c1fd0593c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCutRestrLenExact.lean#L134-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PCutRestrLenExact.lean#L134-L301

import Mathlib
import Definitions.hex_e1.hex_dd.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StCutRestrLenExact
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_34.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionMulInj
import Definitions.hex_8e.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PStepThreeAway
import Definitions.hex_d1.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSurjectiveClosed
import Definitions.hex_02.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PSectionCountDropFiltStep
import Definitions.hex_6f.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PZeroIdealChart
import Definitions.hex_83.hex_b7.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PCutRestrLenExact
import Theorems.hex_c6.hex_a0.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Extension_proof_3fa22c8847fa
import Theorems.hex_ed.hex_27.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_Generated_proof_7390091ed2be
import Theorems.hex_d0.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_NefRestrict_proof_5f3005d2aa4f
import Theorems.hex_a5.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Irrelevant_proof_a0f9d6421b8f
import Theorems.hex_e7.hex_5c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Point_proof_d22f31b4a055
import Theorems.hex_d3.hex_29.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_PrimeFiltration_Restrict_proof_9254d696b6ca
import Theorems.hex_7d.hex_97.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_RestrictTwist_proof_16e6dc336e3c
import Theorems.hex_aa.hex_5a.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionCount_Drop_Filt_Step_proof_ca64482b01d4
import Theorems.hex_04.hex_fe.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionMulInj_proof_0044396e7e6c
import Theorems.hex_a9.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepData_JProper_proof_0fc41ca14e1a
import Theorems.hex_c3.hex_73.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_Away_proof_a384ccc3ade0
import Theorems.hex_ed.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_StepThree_OnW_Gen_proof_7b03b661c17e
import Theorems.hex_c7.hex_a2.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SubvarDrop_proof_4b488f96c14b
import Theorems.hex_08.hex_3b.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SurjectiveClosed_proof_00af9cf61dad
import Theorems.hex_86.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_TwistAlg_proof_fef5e6275e9c
import Theorems.hex_a1.hex_bd.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_VeryAmpleNefPlusAmple_proof_cc5777b7bc68
import Theorems.hex_fb.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_ZeroIdealChart_proof_6f00db9dd451

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman
open MvPolynomial Filter
noncomputable section
universe u w
open GroundTheory.Heights₂.Heights.Kleiman.CutRestrLenExact
variable {S : Type u} [CommRing S] {Ω : Type w} [Field Ω] [Algebra S Ω] {N : ℕ}
  {x : Fin (N + 1) → Ω}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_proof_fb4c1fd0593c (hSC : SurjectiveClosed.Statement.{u, w}) (hFS : FiniteSections.Statement.{u, w}) :
    CutRestrLenExact.Statement.{u, w} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«CutRestrLenExact».«proof» := P2M_GroundTheory_Heights__Heights_Kleiman_CutRestrLenExact_proof_fb4c1fd0593c
