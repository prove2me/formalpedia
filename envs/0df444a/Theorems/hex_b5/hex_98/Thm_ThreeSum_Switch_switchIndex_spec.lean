-- Prove2me | Theorems.hex_b5.hex_98.Thm_ThreeSum_Switch_switchIndex_spec
-- name    : ThreeSum.Switch.switchIndex_spec
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:02:50.520006+00:00
-- url     : https://prove2.me/theorems/b5983ac6-9e5a-447f-b8fc-66b7e6da060d
-- title:
--   Switch: switch Index spec
-- statement:
--   The Switch construction uses the switch Index spec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/Switch.lean#L120-L123
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/Switch.lean#L120-L123

import Definitions.hex_aa.hex_73.Def_Submission_ThreeSum_BandScales
import Mathlib.Data.Finset.Max
import Definitions.hex_e4.hex_a2.Def_Submission_ThreeSum_Switch
set_option autoImplicit false
open ThreeSum ThreeSum.Switch
open Set ThreeSum.Parameters ThreeSum.Scales
set_option maxHeartbeats 0
noncomputable section

theorem ThreeSum.Switch.switchIndex_spec {J j r : ℕ} (hJ : 0 < J) (hj : 20 * j ≤ 13 * J)
    (hr : 0 < r) (heven : 2 ∣ r) :
    switchIndex J j r ≤ r / 2 ∧ accepts J j r (switchIndex J j r) := by sorry
