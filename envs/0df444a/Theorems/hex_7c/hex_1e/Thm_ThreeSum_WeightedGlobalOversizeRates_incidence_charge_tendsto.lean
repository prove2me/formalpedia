-- Prove2me | Theorems.hex_7c.hex_1e.Thm_ThreeSum_WeightedGlobalOversizeRates_incidence_charge_tendsto
-- name    : ThreeSum.WeightedGlobalOversizeRates.incidence_charge_tendsto
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:03:31.708592+00:00
-- url     : https://prove2.me/theorems/7c1e8684-6a28-4850-be2e-4d61d4a74128
-- title:
--   Weighted Global Oversize Rates: incidence charge tendsto
-- statement:
--   The Weighted Global Oversize Rates construction uses the incidence charge tendsto property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryOversizeRates.lean#L152-L158
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryOversizeRates.lean#L152-L158

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_d0.hex_06.Def_Submission_Weighted_Global_TernaryOversizePrime
import Definitions.hex_bf.hex_b2.Def_Submission_Weighted_Global_TernaryFiniteLedger
import Definitions.hex_fb.hex_e2.Def_Submission_Weighted_Global_TernaryOversizeRates
import Theorems.hex_50.hex_69.Thm_ThreeSum_WeightedGlobalFiniteLedger_incidence_charge_tendsto

set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalOversizeRates
open Filter Real WeightedGlobalParameters WeightedGlobalEntropyRates WeightedGlobalCoverScale
open WeightedGlobalLocalParameters WeightedGlobalOversizePrime
open scoped Topology
set_option maxHeartbeats 1000000

theorem ThreeSum.WeightedGlobalOversizeRates.incidence_charge_tendsto {K : ℕ} (hK : 0 < K) :
    Tendsto (incidenceCharge K) atTop (𝓝 (2-partitionEntropy/Hpi+10/K)) := by sorry
