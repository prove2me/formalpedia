-- Prove2me | Theorems.hex_56.hex_28.Thm_ThreeSum_LightTernaryCountFrontend_time_bound
-- name    : ThreeSum.LightTernaryCountFrontend.time_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:10:48.165201+00:00
-- url     : https://prove2.me/theorems/56286b10-25c0-47ca-9549-cd300415c830
-- title:
--   Light Ternary Count Frontend: time bound
-- statement:
--   The Light Ternary Count Frontend construction uses the time bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryCountFrontend.lean#L179-L185
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryCountFrontend.lean#L179-L185

import Definitions.hex_79.hex_4a.Def_Submission_ThreeSum_LightTernaryGroupBankResources
import Definitions.hex_83.hex_aa.Def_Submission_ThreeSum_LightTernaryWantedRows
import Definitions.hex_44.hex_b5.Def_Submission_ThreeSum_LightTernaryCountFrontend
import Theorems.hex_08.hex_34.Thm_ThreeSum_LightMaskBits_time_bound
import Theorems.hex_4f.hex_7b.Thm_ThreeSum_LightSubsetEnumeration_time_bound
import Theorems.hex_79.hex_8d.Thm_ThreeSum_LightTernaryBankAssembly_time_bound
import Theorems.hex_a7.hex_96.Thm_ThreeSum_LightTernaryBankCoordinate_time_bound
import Theorems.hex_d4.hex_8a.Thm_ThreeSum_LightTernaryBankSweep_time_bound
import Theorems.hex_dc.hex_21.Thm_ThreeSum_LightTernaryDivide_time_bound
import Theorems.hex_d3.hex_b9.Thm_ThreeSum_LightTernaryEnumeration_time_bound
import Theorems.hex_2c.hex_14.Thm_ThreeSum_LightTernaryEulerMemo_time_bound
import Theorems.hex_f6.hex_5a.Thm_ThreeSum_LightTernaryEulerMetadata_time_bound
import Theorems.hex_68.hex_27.Thm_ThreeSum_LightTernaryEulerRow_time_bound
import Theorems.hex_4a.hex_eb.Thm_ThreeSum_LightTernaryGroupBankStep_time_bound
import Theorems.hex_bf.hex_d7.Thm_ThreeSum_LightTernaryGroupedBanks_time_bound
import Theorems.hex_53.hex_e2.Thm_ThreeSum_LightTernaryInversePass_time_bound
import Theorems.hex_2e.hex_b6.Thm_ThreeSum_LightTernaryLookup_time_bound
import Theorems.hex_92.hex_3a.Thm_ThreeSum_LightTernaryMetadata_time_bound
import Theorems.hex_1e.hex_aa.Thm_ThreeSum_LightTernaryNearEnumeration_time_bound
import Theorems.hex_f0.hex_75.Thm_ThreeSum_LightTernaryNearSetup_time_bound
import Theorems.hex_c8.hex_5d.Thm_ThreeSum_LightTernaryNearSource_time_bound
import Theorems.hex_2a.hex_e2.Thm_ThreeSum_LightTernaryPass_time_bound
import Theorems.hex_a5.hex_f2.Thm_ThreeSum_LightTernaryPredecessorTable_time_bound
import Theorems.hex_b5.hex_41.Thm_ThreeSum_LightTernaryPredecessor_time_bound
import Theorems.hex_91.hex_a0.Thm_ThreeSum_LightTernaryQueryLookup_time_bound
import Theorems.hex_40.hex_d4.Thm_ThreeSum_LightTernaryRankTable_time_bound

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightTernaryCountFrontend
open Light ThreeSum.LightSubsetAddress ThreeSum.TernaryJointType ThreeSum.TernaryBank
open ThreeSum.TernaryCodeSemantics ThreeSum.TernaryFrozenQueryStages ThreeSum.TernaryBankStageModel
open ThreeSum.LightTernaryNearPair ThreeSum.LightTernaryWantedRowDispatch ThreeSum.LightTernaryPreparedState
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

theorem ThreeSum.LightTernaryCountFrontend.time_bound (groups N L n count t : ℕ) :
    time groups N L n count t≤40000*(groups+1)*(N+1)*(N+L+1)*(n+1)+(count+1)*(t+1000) := by sorry
