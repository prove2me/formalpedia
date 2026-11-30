-- Prove2me | Theorems.hex_ad.hex_bb.Thm_ThreeSum_TernaryColorPreludeResources_width_le
-- name    : ThreeSum.TernaryColorPreludeResources.width_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:00:34.139015+00:00
-- url     : https://prove2.me/theorems/adbb1e16-fc55-4d9d-8a55-dcf3f628cf3e
-- title:
--   Ternary Color Prelude Resources: width le
-- statement:
--   The Ternary Color Prelude Resources construction uses the width le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryColorPreludeResources.lean#L22-L24
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/TernaryColorPreludeResources.lean#L22-L24

import Definitions.hex_c5.hex_0e.Def_Submission_ThreeSum_LightTernaryColorPrelude
import Definitions.hex_1d.hex_8d.Def_Submission_ThreeSum_PolynomialResources
import Definitions.hex_b8.hex_e3.Def_Submission_ThreeSum_ArithmeticStageBounds
import Definitions.hex_bf.hex_80.Def_Submission_ThreeSum_TernaryColorPreludeResources_w3sum_ac885d1
import Theorems.hex_63.hex_1c.Thm_ThreeSum_ColorBandBounds_width_le

set_option autoImplicit false
open ThreeSum ThreeSum.TernaryColorPreludeResources
open Light LightTernaryColorPrelude LightColorParametersCosts StageBounds
open Filter
open scoped Topology
set_option maxHeartbeats 6000000
set_option maxRecDepth 20000

theorem ThreeSum.TernaryColorPreludeResources.width_le (n : ℕ) : width n≤ n+1 := by sorry
