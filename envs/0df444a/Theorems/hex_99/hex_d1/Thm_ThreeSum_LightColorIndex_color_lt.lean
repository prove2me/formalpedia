-- Prove2me | Theorems.hex_99.hex_d1.Thm_ThreeSum_LightColorIndex_color_lt
-- name    : ThreeSum.LightColorIndex.color_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:52:37.530054+00:00
-- url     : https://prove2.me/theorems/99d12859-ac0f-4b76-b878-4599c1bd913e
-- title:
--   Light Color Index: color lt
-- statement:
--   The Light Color Index construction uses the color lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightColorIndex.lean#L31-L32
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightColorIndex.lean#L31-L32

import Definitions.hex_d8.hex_a7.Def_Submission_ThreeSum_LightMaskErase
import Definitions.hex_c0.hex_68.Def_Submission_ThreeSum_MaskDecode
import Definitions.hex_2e.hex_2b.Def_Submission_ThreeSum_Coloring
import Definitions.hex_93.hex_63.Def_Submission_ThreeSum_LightColorIndex
set_option autoImplicit false
open ThreeSum ThreeSum.LightColorIndex
open Light LightSubsetAddress
variable {lim : Limits} {P : Program}

theorem ThreeSum.LightColorIndex.color_lt {W : ℕ} (p : Coloring.Parameter W) (m : ℕ) : color p m < 3 := by sorry
