-- Prove2me | Theorems.hex_96.hex_35.Thm_ThreeSum_WeightedGlobalGoodOutputCatalog_fixed_output_cap
-- name    : ThreeSum.WeightedGlobalGoodOutputCatalog.fixed_output_cap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:07:17.63666+00:00
-- url     : https://prove2.me/theorems/96352030-6a4b-4104-ab57-7d9767d963c0
-- title:
--   Weighted Global Good Output Catalog: fixed output cap
-- statement:
--   The Weighted Global Good Output Catalog construction uses the fixed output cap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryGoodOutputCatalog.lean#L36-L59
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryGoodOutputCatalog.lean#L36-L59

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_8e.hex_15.Def_Submission_Weighted_Global_TernaryLiteralOutputCap
import Definitions.hex_15.hex_9a.Def_Submission_Weighted_Global_TernaryCoverGoodMaps
import Definitions.hex_5d.hex_59.Def_Submission_ThreeSum_TernaryFixedDictionaries
import Definitions.hex_37.hex_78.Def_Submission_ThreeSum_TernaryWantedRadix
import Definitions.hex_d6.hex_a0.Def_Submission_ThreeSum_TernaryCodeSemantics
import Mathlib.Algebra.Order.Floor.Div
import Definitions.hex_2c.hex_57.Def_Submission_Weighted_Global_TernaryGoodOutputCatalog
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalGoodOutputCatalog
open Finset TernaryJointType TernaryCoverLocal TernaryCoverHashes
open WeightedGlobalCoverGoodMaps TernaryCoverFibers WeightedGlobalLocalParameters WeightedGlobalPartitionCount
attribute [local instance] Classical.propDecidable
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable {m p : ℕ} [Fact p.Prime]

theorem ThreeSum.WeightedGlobalGoodOutputCatalog.fixed_output_cap (τ : ℕ) (w : Weight m p)
    (hgood : w∉rawBadMaps m p τ) (o : ZMod p) :
    Rbar m*outputFiberCount (native w) o≤partitionLoss (2380004124000*m) (292746547000*m)*p*τ := by sorry
