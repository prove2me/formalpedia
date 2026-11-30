-- Prove2me | Theorems.hex_67.hex_78.Thm_ThreeSumApsp_IsBigOPow_add
-- name    : ThreeSumApsp.IsBigOPow.add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:01:52.65942+00:00
-- url     : https://prove2.me/theorems/6778b8c1-f2f7-43ce-974e-fe8152e48613
-- title:
--   Is Big OPow: add
-- statement:
--   `O(n^a) + O(n^a) = O(n^a)`.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Util/Asymptotics/PowPolylog.lean#L82-L84
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Util/Asymptotics/PowPolylog.lean#L82-L84

import Definitions.hex_e2.hex_bb.Def_Submission_PaperStatements
import Definitions.hex_a3.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_Dominated
import Definitions.hex_d6.hex_e7.Def_Submission_ThreeSumApsp_Util_Asymptotics_Powers
import Definitions.hex_1b.hex_76.Def_Submission_ThreeSumApsp_Util_Log
import Definitions.hex_72.hex_8b.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowPolylog
import Theorems.hex_f5.hex_73.Thm_ThreeSumApsp_Dominated_add

set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f g : ℕ → ℝ} {a b : ℝ}
open ThreeSumApsp.IsBigOPow

theorem ThreeSumApsp.IsBigOPow.add (hf : IsBigOPow f a) (hg : IsBigOPow g a) :
    IsBigOPow (fun n => f n + g n) a := by sorry
