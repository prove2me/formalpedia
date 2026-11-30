-- Prove2me | Theorems.hex_91.hex_a0.Thm_ThreeSum_LightTernaryQueryLookup_time_bound
-- name    : ThreeSum.LightTernaryQueryLookup.time_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:38:56.940999+00:00
-- url     : https://prove2.me/theorems/91a02a8b-705f-4c1c-bdff-52ed16658684
-- title:
--   Light Ternary Query Lookup: time bound
-- statement:
--   The Light Ternary Query Lookup construction uses the time bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryQueryLookup.lean#L77-L79
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightTernaryQueryLookup.lean#L77-L79

import Definitions.hex_dc.hex_db.Def_Submission_ThreeSum_LightTernaryLookup
import Definitions.hex_3a.hex_b7.Def_Submission_ThreeSum_LightTernaryQueryLookup
import Theorems.hex_2e.hex_b6.Thm_ThreeSum_LightTernaryLookup_time_bound

set_option autoImplicit false
open ThreeSum ThreeSum.LightTernaryQueryLookup
open Light ThreeSum.LightSubsetAddress
variable {lim : Limits} {P : Program}

theorem ThreeSum.LightTernaryQueryLookup.time_bound (L : ℕ) : time L ≤ 300*(L+1) := by sorry
