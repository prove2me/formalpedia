-- Prove2me | Theorems.hex_a8.hex_69.Thm_ThreeSumApsp_IsPowPolylog_congr
-- name    : ThreeSumApsp.IsPowPolylog.congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:46:15.667284+00:00
-- url     : https://prove2.me/theorems/a8690781-7cf7-4b4f-90e7-108384073e3d
-- title:
--   Is Pow Polylog: congr
-- statement:
--   If `f = Õ(n^a)` and `g n = f n` for all large `n`, then `g = Õ(n^a)`.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Util/Asymptotics/PowPolylog.lean#L274-L276
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Util/Asymptotics/PowPolylog.lean#L274-L276

import Definitions.hex_e2.hex_bb.Def_Submission_PaperStatements
import Definitions.hex_a3.hex_5f.Def_Submission_ThreeSumApsp_Util_Asymptotics_Dominated
import Definitions.hex_d6.hex_e7.Def_Submission_ThreeSumApsp_Util_Asymptotics_Powers
import Definitions.hex_1b.hex_76.Def_Submission_ThreeSumApsp_Util_Log
import Definitions.hex_72.hex_8b.Def_Submission_ThreeSumApsp_Util_Asymptotics_PowPolylog
import Theorems.hex_27.hex_02.Thm_ThreeSumApsp_Dominated_congr

set_option autoImplicit false
section
open Filter Asymptotics
open ThreeSumApsp
variable {f g : ℕ → ℝ} {a b : ℝ}
open ThreeSumApsp.IsPowPolylog

theorem ThreeSumApsp.IsPowPolylog.congr (hf : IsPowPolylog f a) (h : f =ᶠ[atTop] g) : IsPowPolylog g a := by sorry
