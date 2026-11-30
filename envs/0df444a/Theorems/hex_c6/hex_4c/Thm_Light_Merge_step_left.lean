-- Prove2me | Theorems.hex_c6.hex_4c.Thm_Light_Merge_step_left
-- name    : Light.Merge.step_left
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:09:41.234079+00:00
-- url     : https://prove2.me/theorems/c64c460e-b8d7-4ec6-a9ec-cec86be6f174
-- title:
--   Merge: step left
-- statement:
--   The Merge construction uses the step left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Lib/Merge.lean#L33-L36
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Lib/Merge.lean#L33-L36

import Definitions.hex_6c.hex_66.Def_Submission_ThreeSumApsp_Lang_Lib_Seg
import Definitions.hex_97.hex_c7.Def_Submission_ThreeSumApsp_Lang_Tactics
import Definitions.hex_45.hex_d0.Def_Submission_ThreeSumApsp_Lang_Lib_Merge
set_option autoImplicit false
section
open Light
variable {lim : Limits} {P : Program} {d : ℕ}
open Light.Merge
variable {l r : List ℤ} {i j : ℕ}

theorem Light.Merge.step_left (hi : i < l.length) (hj : j < r.length) (h : l[i] ≤ r[j]) :
    (l.drop i).merge (r.drop j) = l[i] :: (l.drop (i + 1)).merge (r.drop j) := by sorry
