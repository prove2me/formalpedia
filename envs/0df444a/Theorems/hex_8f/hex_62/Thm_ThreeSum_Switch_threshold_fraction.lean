-- Prove2me | Theorems.hex_8f.hex_62.Thm_ThreeSum_Switch_threshold_fraction
-- name    : ThreeSum.Switch.threshold_fraction
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:37:49.06478+00:00
-- url     : https://prove2.me/theorems/8f6271f8-f2f2-4d66-8920-b58243440139
-- title:
--   Switch: threshold fraction
-- statement:
--   The Switch construction uses the threshold fraction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/Switch.lean#L71-L83
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/Switch.lean#L71-L83

import Definitions.hex_aa.hex_73.Def_Submission_ThreeSum_BandScales
import Mathlib.Data.Finset.Max
import Definitions.hex_e4.hex_a2.Def_Submission_ThreeSum_Switch
set_option autoImplicit false
open ThreeSum ThreeSum.Switch
open Set ThreeSum.Parameters ThreeSum.Scales
set_option maxHeartbeats 0
noncomputable section

theorem ThreeSum.Switch.threshold_fraction {J j : ℕ} (hJ : 0 < J) (hj : j < J) :
    switchThreshold ((j : ℝ) / J) =
      (291 * (J : ℝ) + 1000 * j) / (1000 * ((J - j : ℕ) : ℝ)) := by sorry
