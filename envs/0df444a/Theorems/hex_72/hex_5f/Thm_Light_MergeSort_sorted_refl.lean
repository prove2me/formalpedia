-- Prove2me | Theorems.hex_72.hex_5f.Thm_Light_MergeSort_sorted_refl
-- name    : Light.MergeSort.sorted_refl
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T10:10:20.897727+00:00
-- url     : https://prove2.me/theorems/725f458c-09f0-46cb-8c19-427bddb095d7
-- title:
--   Merge Sort: sorted refl
-- statement:
--   A list of at most one number is sorted.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Lib/MergeSort.lean#L106-L111
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSumApsp/Lang/Lib/MergeSort.lean#L106-L111

import Definitions.hex_6a.hex_4b.Def_Submission_ThreeSumApsp_Lang_Lib_Copy
import Definitions.hex_18.hex_74.Def_Submission_ThreeSumApsp_Lang_Lib_Logs
import Definitions.hex_45.hex_d0.Def_Submission_ThreeSumApsp_Lang_Lib_Merge
import Definitions.hex_88.hex_3a.Def_Submission_ThreeSumApsp_Lang_Lib_MergeSort
set_option autoImplicit false
section
open Light
variable {lim : Limits} {P : Program}
open Light.MergeSort

theorem Light.MergeSort.sorted_refl {μ : ℕ → ℤ} {a fr : ℕ} {L : List ℤ} (hseg : Seg μ a L) (hL : L.length ≤ 1) :
    Sorted μ a fr L μ := by sorry
