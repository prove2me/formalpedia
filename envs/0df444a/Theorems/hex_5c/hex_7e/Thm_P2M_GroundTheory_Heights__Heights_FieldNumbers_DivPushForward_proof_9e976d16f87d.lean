-- Prove2me | Theorems.hex_5c.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPushForward_proof_9e976d16f87d
-- name    : P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPushForward_proof_9e976d16f87d
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:58:49.9994+00:00
-- url     : https://prove2.me/theorems/5c7eea90-e458-5ec4-8e41-0f49838b0a35
-- title:
--   P2 M Ground Theory Heights  Heights Field Numbers Div Push Forward proof 9e976d16f87d: P2 M Ground Theory Heights  Heights Field Numbers Div Push Forward proof 9e976d16f87d
-- statement:
--   The P2 M Ground Theory Heights  Heights Field Numbers Div Push Forward proof 9e976d16f87d construction uses the P2 M Ground Theory Heights  Heights Field Numbers Div Push Forward proof 9e976d16f87d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PDivPushForward.lean#L17-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FieldsOfNumbers/PDivPushForward.lean#L17-L103

import Mathlib
import Definitions.hex_e4.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsDivPushForward
import Definitions.hex_47.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsContractRelDimLe
import Definitions.hex_ca.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_StatementsDivPushForwardLocal
import Definitions.hex_52.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDivCycleSupport
import Definitions.hex_c3.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PPFDegree
import Definitions.hex_93.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDivPushForward
import Theorems.hex_45.hex_14.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_CutRational_proof_c27e72dcc134
import Theorems.hex_e9.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivCycleSupport_proof_d61a65c793bb
import Theorems.hex_23.hex_fc.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPrincipalDegree_proof_91cbdf9130a4
import Theorems.hex_2e.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ExistsForm_proof_d5dace6f400d
import Theorems.hex_dc.hex_c9.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_proof_0aacacc92e0d
import Theorems.hex_6f.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_RelevantPrimeDimGe_proof_f3a1f51a2659

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FieldNumbers
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
universe u

theorem P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPushForward_proof_9e976d16f87d (hC : ContractRelDimLe.Statement.{u})
    (hL : DivPushForwardLocal.Statement.{u}) : DivPushForward.Statement.{u} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FieldNumbers».«DivPushForward».«proof» := P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPushForward_proof_9e976d16f87d
