-- Prove2me | Theorems.hex_65.hex_c4.Thm_ThreeSum_LightWeightedSourceCountHost_libraries_length
-- name    : ThreeSum.LightWeightedSourceCountHost.libraries_length
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:20:30.442519+00:00
-- url     : https://prove2.me/theorems/65c405f8-ded6-42e5-a0cf-3a864ca88cd6
-- title:
--   Light Weighted Source Count Host: libraries length
-- statement:
--   The Light Weighted Source Count Host construction uses the libraries length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/SourceCountHost.lean#L73-L76
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/Weighted/SourceCountHost.lean#L73-L76

import Definitions.hex_9f.hex_b5.Def_Submission_ThreeSum_LightTernarySourceHost
import Definitions.hex_f6.hex_2a.Def_Submission_Weighted_CountFrontend
import Definitions.hex_5f.hex_de.Def_Submission_ThreeSum_TernarySourceHostModel
import Definitions.hex_5c.hex_03.Def_Submission_Weighted_SourceCountHost
set_option autoImplicit false
noncomputable section
open ThreeSum ThreeSum.LightWeightedSourceCountHost
open Light
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000

theorem ThreeSum.LightWeightedSourceCountHost.libraries_length (xl yl zl xr yr zr : List ℤ) :
    (libraries xl yl zl xr yr zr).length=134 := by sorry
