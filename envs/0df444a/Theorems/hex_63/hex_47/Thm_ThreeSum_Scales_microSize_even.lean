-- Prove2me | Theorems.hex_63.hex_47.Thm_ThreeSum_Scales_microSize_even
-- name    : ThreeSum.Scales.microSize_even
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:33:42.431968+00:00
-- url     : https://prove2.me/theorems/634797a6-67f7-4e98-846f-964cb4a7012c
-- title:
--   Scales: micro Size even
-- statement:
--   The Scales construction uses the micro Size even property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/Scales.lean#L69-L70
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/Scales.lean#L69-L70

import Definitions.hex_cb.hex_a3.Def_Submission_ThreeSum_BinomialEntropy
import Definitions.hex_30.hex_25.Def_Submission_ThreeSum_Asymptotics
import Definitions.hex_f2.hex_33.Def_Submission_ThreeSum_PrimeDensity
import Definitions.hex_1d.hex_44.Def_Submission_ThreeSum_LocalCoverBounds
import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Sqrt
import Definitions.hex_96.hex_36.Def_Submission_ThreeSum_Scales
set_option autoImplicit false
open ThreeSum ThreeSum.Scales
open Filter Real
open scoped Topology

theorem ThreeSum.Scales.microSize_even (m : ℕ) : 2 ∣ microSize m := by sorry
