-- Prove2me | Theorems.hex_93.hex_79.Thm_ThreeSum_SharedReportingBankLevels_switch_le
-- name    : ThreeSum.SharedReportingBankLevels.switch_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:37:27.980652+00:00
-- url     : https://prove2.me/theorems/93795c9c-71cc-49e4-929a-cbc2d9143786
-- title:
--   Shared Reporting Bank Levels: switch le
-- statement:
--   The Shared Reporting Bank Levels construction uses the switch le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/SharedReportingBankLevels.lean#L46-L48
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/SharedReportingBankLevels.lean#L46-L48

import Definitions.hex_37.hex_eb.Def_Submission_ThreeSum_SharedReportingBankMemory
import Definitions.hex_27.hex_a2.Def_Submission_ThreeSum_LightSwitchDepth
import Definitions.hex_4e.hex_5d.Def_Submission_ThreeSum_SharedReportingBankLevels
set_option autoImplicit false
open ThreeSum ThreeSum.SharedReportingBankLevels
open Light SubsetAddress LightReportingPrefixCatalog LightReportingSuffixCatalog
open SharedReportingBankLayout SharedReportingBankData
set_option maxHeartbeats 1400000

theorem ThreeSum.SharedReportingBankLevels.switch_le {h J k : ℕ} (hk : k ≤ LightSwitchDepth.depth J) :
    switch h J k ≤ residual h J k := by sorry
