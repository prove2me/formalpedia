-- Prove2me | Theorems.hex_94.hex_33.Thm_ThreeSumApsp_isBigOPow_rpow
-- name    : ThreeSumApsp.isBigOPow_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:03:21.435398+00:00
-- url     : https://prove2.me/theorems/943359d2-fc1e-4557-9128-5d2bb1e5b3ad
-- title:
--   Three Sum Apsp: is Big OPow rpow
-- statement:
--   `n ^ a = O(n^a)`.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Util/Asymptotics/PowPolylog.lean#L43-L44
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Util/Asymptotics/PowPolylog.lean#L43-L44

import Definitions.hex_e2.hex_bb.Def_Submission_PaperStatements
import Definitions.hex_a3.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_Dominated
import Definitions.hex_d6.hex_e7.Def_Submission_ThreeSumApsp_Util_Asymptotics_Powers
import Definitions.hex_1b.hex_76.Def_Submission_ThreeSumApsp_Util_Log
import Definitions.hex_72.hex_8b.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowPolylog
set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f g : ℕ → ℝ} {a b : ℝ}

theorem ThreeSumApsp.isBigOPow_rpow (a : ℝ) : IsBigOPow (fun n : ℕ => (n : ℝ) ^ a) a := by sorry
