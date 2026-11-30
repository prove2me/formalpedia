-- Prove2me | Theorems.hex_b5.hex_ee.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpFibreDegree_proof_58fbd29bad38
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpFibreDegree_proof_58fbd29bad38
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:22:04.62003+00:00
-- url     : https://prove2.me/theorems/b5eef1e7-ab9f-44a7-8142-75b05cbbd330
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Fibre Degree proof 58fbd29bad38: P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Fibre Degree proof 58fbd29bad38
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Fibre Degree proof 58fbd29bad38 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR Blow Up Fibre Degree proof 58fbd29bad38 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpFibreDegree.lean#L14-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PBlowUpFibreDegree.lean#L14-L87

import Mathlib
import Definitions.hex_09.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBlowUpFibreDegreeCut
import Definitions.hex_ab.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_LiftFormNotMemBlowUpOf
import Definitions.hex_77.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PBlowUpFibreDegree
import Theorems.hex_7d.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpDecomposition_proof_b4e6cb9e488f
import Theorems.hex_41.hex_40.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_MultAtPrimeAtMinimal_proof_af70a5a37a53

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
universe u

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpFibreDegree_proof_58fbd29bad38 (ha : HomLocRingLocal.Statement.{u}) (hb : DivCycleHomLoc.Statement.{u})
    (hc : FiniteBirationalLength.Statement.{u}) (hd : BlowUpFibreSemilocal.Statement.{u}) :
    BlowUpFibreDegree.Statement.{u} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«BlowUpFibreDegree».«proof» := P2M_GroundTheory_Heights__Heights_NumbersDVR_BlowUpFibreDegree_proof_58fbd29bad38
