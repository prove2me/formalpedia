-- Prove2me | Theorems.hex_8d.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdNormCont_proof_24f6a2158d7b
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdNormCont_proof_24f6a2158d7b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:51:28.201443+00:00
-- url     : https://prove2.me/theorems/8d7a1690-3e3b-5a58-9d41-05e97e6d82d2
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Bd Norm Cont proof 24f6a2158d7b: P2 M Ground Theory Heights  Heights Analytic Limit Bd Norm Cont proof 24f6a2158d7b
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Bd Norm Cont proof 24f6a2158d7b construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Bd Norm Cont proof 24f6a2158d7b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PBdNormCont.lean#L10-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PBdNormCont.lean#L10-L29

import Mathlib
import Definitions.hex_10.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StRegSectionParts
import Definitions.hex_18.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PBdNormCont
import Theorems.hex_05.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceRate_proof_cb615c5b80b4
import Theorems.hex_fc.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceSigned_proof_f96141aa57a0
import Theorems.hex_33.hex_37.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergySum_proof_8c8ac0b7b261
import Theorems.hex_6a.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TelescopingFamily_proof_620a6ef5de6f
import Theorems.hex_f9.hex_29.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Telescoping_proof_3d108e34d8f5

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdNormCont_proof_24f6a2158d7b (hCC : ChartCont.Statement) (hEq : BdEqHolo.Statement) :
    BdNormCont.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«BdNormCont».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_BdNormCont_proof_24f6a2158d7b
