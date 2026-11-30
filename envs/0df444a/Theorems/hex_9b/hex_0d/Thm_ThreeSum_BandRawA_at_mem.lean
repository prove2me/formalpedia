-- Prove2me | Theorems.hex_9b.hex_0d.Thm_ThreeSum_BandRawA_at_mem
-- name    : ThreeSum.BandRawA.at_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T09:33:26.961524+00:00
-- url     : https://prove2.me/theorems/9b0d5d1b-74b7-448c-a687-28491225c8af
-- title:
--   Band Raw A: at mem
-- statement:
--   The Band Raw A construction uses the at mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BandRawAIndex.lean#L84-L87
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/BandRawAIndex.lean#L84-L87

import Definitions.hex_0f.hex_1f.Def_Submission_ThreeSum_BandRawAMemory
import Definitions.hex_30.hex_31.Def_Submission_ThreeSum_BandRawAIndex
set_option autoImplicit false
open ThreeSum ThreeSum.BandRawA
open BandCandidateRows
set_option maxHeartbeats 1700000
set_option maxRecDepth 7000

theorem ThreeSum.BandRawA.at_mem {n g k : ℕ} {rs : List Record}
    (hk : k < (items n g rs).length) : labelAt n g rs k ∈ items n g rs := by sorry
