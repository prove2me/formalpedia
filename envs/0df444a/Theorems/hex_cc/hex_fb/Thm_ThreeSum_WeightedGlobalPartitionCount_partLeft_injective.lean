-- Prove2me | Theorems.hex_cc.hex_fb.Thm_ThreeSum_WeightedGlobalPartitionCount_partLeft_injective
-- name    : ThreeSum.WeightedGlobalPartitionCount.partLeft_injective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:58:19.86082+00:00
-- url     : https://prove2.me/theorems/ccfbedb2-a7a3-4e85-97af-b196dff00aef
-- title:
--   Weighted Global Partition Count: part Left injective
-- statement:
--   The Weighted Global Partition Count construction uses the part Left injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryPartitionCount.lean#L109-L129
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryPartitionCount.lean#L109-L129

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_31.hex_22.Def_Submission_ThreeSum_TernaryTypeLowerBound
import Definitions.hex_c2.hex_49.Def_Submission_ThreeSum_LocalGraph
import Definitions.hex_40.hex_42.Def_Submission_ThreeSum_TernaryCoverPartitionLower
import Definitions.hex_f6.hex_c9.Def_Submission_Weighted_GlobalLocalParameters
import Mathlib.Tactic
import Definitions.hex_4b.hex_a9.Def_Submission_Weighted_Global_TernaryPartitionCount
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalPartitionCount
open Finset TernaryJointType TernaryCoverLocal TernaryCoverRegularity TernaryCoverOutputCap
open TernaryTypeLowerBound

theorem ThreeSum.WeightedGlobalPartitionCount.partLeft_injective {t r s : ℕ} : Function.Injective (partLeft (t := t) (r := r) (s := s)) := by sorry
