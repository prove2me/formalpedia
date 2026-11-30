-- Prove2me | Theorems.hex_d6.hex_8e.Thm_Light_TriInst_Pre_mono
-- name    : Light.TriInst.Pre.mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T08:16:26.77087+00:00
-- url     : https://prove2.me/theorems/d68e8c10-a957-403f-b9ff-f83bcd4f9b48
-- title:
--   Pre: mono
-- statement:
--   The free pointer may grow.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Programs/Tasks.lean#L72-L77
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Programs/Tasks.lean#L72-L77

import Definitions.hex_91.hex_82.Def_Submission_ThreeSumApsp_Lang_Lib_ArrayAt
import Definitions.hex_97.hex_c7.Def_Submission_ThreeSumApsp_Lang_Tactics
import Definitions.hex_9e.hex_f0.Def_Submission_ThreeSumApsp_Lang_Tasks
import Definitions.hex_15.hex_b4.Def_Submission_ThreeSumApsp_Spec_Sec3_Problems
import Definitions.hex_0c.hex_19.Def_Submission_ThreeSumApsp_Util_Flag
import Definitions.hex_90.hex_66.Def_Submission_ThreeSumApsp_Programs_Tasks
import Theorems.hex_8f.hex_7e.Thm_Light_ArrayAt_mono
import Theorems.hex_0d.hex_4d.Thm_Light_Ends_mono
import Theorems.hex_e5.hex_79.Thm_Light_ListAt_mono
import Theorems.hex_7f.hex_25.Thm_Light_Meets_mono
import Theorems.hex_11.hex_cf.Thm_Light_Need_Ok_mono
import Theorems.hex_7e.hex_a9.Thm_Light_SameOn_mono
import Theorems.hex_f9.hex_af.Thm_Light_SameOutside_mono
import Theorems.hex_37.hex_d6.Thm_Light_SolvedIn_mono

set_option autoImplicit false
section
open ThreeSumApsp
open Light
open ThreeSumApsp.Spec

theorem Light.TriInst.Pre.mono {x : TriInst} {μ : ℕ → ℤ} {fr fr' : ℕ} (h : x.Pre μ fr) (hfr : fr ≤ fr') :
    x.Pre μ fr' := by sorry
