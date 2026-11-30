-- Prove2me | Theorems.hex_84.hex_70.Thm_ThreeSum_EncodedColorWantedCosts_word_mono
-- name    : ThreeSum.EncodedColorWantedCosts.word_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T13:46:48.065693+00:00
-- url     : https://prove2.me/theorems/8470590c-04cd-42f7-800a-3c8a9c635d26
-- title:
--   Encoded Color Wanted Costs: word mono
-- statement:
--   The Encoded Color Wanted Costs construction uses the word mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/EncodedColorWantedCosts.lean#L96-L101
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/EncodedColorWantedCosts.lean#L96-L101

import Definitions.hex_a6.hex_a0.Def_Submission_ThreeSum_LightEncodedColorWantedSources
import Definitions.hex_31.hex_0d.Def_Submission_ThreeSum_EncodedColorWantedCosts
import Theorems.hex_3d.hex_0a.Thm_ThreeSum_LightRadixKeys_word_mono
import Theorems.hex_17.hex_46.Thm_ThreeSum_ModuloRuntime_word_mono
import Theorems.hex_cf.hex_38.Thm_ThreeSum_SourceBandBankLayout_word_mono
import Theorems.hex_8a.hex_33.Thm_ThreeSum_SourceFiniteCosts_word_mono

set_option autoImplicit false
open ThreeSum ThreeSum.EncodedColorWantedCosts
open Light WantedResidueKeys
set_option maxHeartbeats 1800000

theorem ThreeSum.EncodedColorWantedCosts.word_mono {P P' M h J U len len' : ℕ} (hP : P ≤ P') (hlen : len ≤ len') :
    LightGuardedWanted.word P M h J U len ≤ LightGuardedWanted.word P' M h J U len' := by sorry
