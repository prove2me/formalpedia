-- Prove2me | Theorems.hex_95.hex_d7.Thm_ThreeSum_WeightedGlobalCoverFrequency_actual_cover_frequency_poly
-- name    : ThreeSum.WeightedGlobalCoverFrequency.actual_cover_frequency_poly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:58:11.385373+00:00
-- url     : https://prove2.me/theorems/95d76f13-8cd4-4c4d-a6f5-f89e8a6c3c02
-- title:
--   Weighted Global Cover Frequency: actual cover frequency poly
-- statement:
--   The Weighted Global Cover Frequency construction uses the actual cover frequency poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryCoverFrequency.lean#L123-L135
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/Global/TernaryCoverFrequency.lean#L123-L135

import Definitions.hex_36.hex_49.Def_Submission_Weighted_GlobalBank
import Definitions.hex_15.hex_9a.Def_Submission_Weighted_Global_TernaryCoverGoodMaps
import Definitions.hex_eb.hex_65.Def_Submission_ThreeSum_Greedy
import Definitions.hex_4b.hex_a9.Def_Submission_Weighted_Global_TernaryPartitionCount
import Definitions.hex_93.hex_21.Def_Submission_Weighted_Global_TernaryCoverFrequency
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.WeightedGlobalCoverFrequency
open Finset TernaryJointType TernaryCoverLocal WeightedGlobalLocalParameters
open WeightedGlobalCoverGoodMaps
open scoped BigOperators
variable (m p : ℕ) [Fact p.Prime]

theorem ThreeSum.WeightedGlobalCoverFrequency.actual_cover_frequency_poly (hp : 4 < p)
    (hlo : (vertices (fixedLength m) (fixedPi m)).card*
      (2^(fixedPi m 1)*3^(fixedPi m 2)) ≤ p^2)
    (hup : p^2 ≤ 16*(vertices (fixedLength m) (fixedPi m)).card*
      (2^(fixedPi m 1)*3^(fixedPi m 2)))
    (B k τ : ℕ) (hτ : 0 < τ)
    (hB : 8*(p+(fieldVertices (fixedLength m) p (fixedAlpha m)).card) ≤ B*p)
    (hguard : 16*p^4*B^2*3^(4*k^2) ≤ τ^k*Fintype.card (ActualEdge m))
    (t : ZMod p × ZMod p) :
    Fintype.card (Weight m p) ≤ frequencyFactor m*
      (univ.filter fun w => Covers m p B τ w t).card := by sorry
