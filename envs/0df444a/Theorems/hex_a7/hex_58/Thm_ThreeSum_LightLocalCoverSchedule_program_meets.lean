-- Prove2me | Theorems.hex_a7.hex_58.Thm_ThreeSum_LightLocalCoverSchedule_program_meets
-- name    : ThreeSum.LightLocalCoverSchedule.program_meets
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-03T11:51:31.843197+00:00
-- url     : https://prove2.me/theorems/a7586e5f-298c-4ee7-bab6-c61c8fec5874
-- title:
--   Light Local Cover Schedule: program meets
-- statement:
--   The Light Local Cover Schedule construction uses the program meets property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightLocalCoverSchedule.lean#L141-L163
-- source:
--   https://github.com/Wang-jiong-han/3sum-weighted-cache/blob/ac885d10bdbf723c3e0549198f9345bedf2a4131/Submission/ThreeSum/LightLocalCoverSchedule.lean#L141-L163

import Definitions.hex_5f.hex_f7.Def_Submission_ThreeSum_LightLocalCoverTransport
import Definitions.hex_5e.hex_d8.Def_Submission_ThreeSum_LocalCoverMatrix
import Definitions.hex_15.hex_95.Def_Submission_ThreeSum_WeightEnumeration
import Definitions.hex_e3.hex_6d.Def_Submission_ThreeSum_LightCoverGreedy
import Definitions.hex_c3.hex_eb.Def_Submission_ThreeSum_LightLocalCoverSchedule
import Theorems.hex_4c.hex_1a.Thm_ThreeSum_LightBooleanDot_program_meets
import Theorems.hex_b5.hex_ea.Thm_ThreeSum_LightCoverGreedy_program_meets
import Theorems.hex_3c.hex_de.Thm_ThreeSum_LightCoverScores_program_meets
import Theorems.hex_1d.hex_9a.Thm_ThreeSum_LightCoverSelect_program_meets
import Theorems.hex_7b.hex_25.Thm_ThreeSum_LightCoverUpdate_program_meets
import Theorems.hex_71.hex_2d.Thm_ThreeSum_LightMaskBits_program_meets
import Theorems.hex_8c.hex_ca.Thm_ThreeSum_LightMaskErase_program_meets
import Theorems.hex_25.hex_f6.Thm_ThreeSum_LightMaskHashes_program_meets
import Theorems.hex_11.hex_fd.Thm_ThreeSum_LightOneHot_program_meets
import Theorems.hex_e6.hex_aa.Thm_ThreeSum_LightPairFlags_program_meets
import Theorems.hex_0e.hex_35.Thm_ThreeSum_LightResidueHistogram_program_meets
import Theorems.hex_7f.hex_c0.Thm_ThreeSum_LightSmallDivide_program_meets

set_option autoImplicit false
open ThreeSum ThreeSum.LightLocalCoverSchedule
open Finset LocalHashMoments LocalCoverBounds GlobalEncoding

theorem ThreeSum.LightLocalCoverSchedule.program_meets {lim : Light.Limits} {d : ℕ}
    {μ : ℕ → ℤ} {h src activePtr : ℕ}
    (hw : (lim.space : ℤ) ≤ lim.word) (hd : d+2 < lim.depth)
    (hsrc : src+rows h*cols h ≤ activePtr)
    (hspace : activePtr+LightCoverGreedy.total (rows h) (cols h) (scheduleSize h) ≤ lim.space)
    (hread : ∀ i < rows h, ∀ r < cols h, μ (src+i*cols h+r) = (matrix h i r : ℤ))
    (hword : (1 : ℤ) ≤ lim.word) :
    Light.Meets lim LightCoverGreedy.program 0 d [src,activePtr,rows h,cols h,scheduleSize h] μ
      (LightCoverGreedy.time (rows h) (cols h) (scheduleSize h))
      (fun r μ' => r = (LightCoverGreedy.out activePtr (rows h) (cols h) : ℤ) ∧
        (∀ s : Occurrence h,
          μ' (LightCoverGreedy.out activePtr (rows h) (cols h)+s.val) = (candidateAt h s : ℤ)) ∧
        Light.SameOutside μ μ' activePtr (LightCoverGreedy.total (rows h) (cols h) (scheduleSize h))) := by sorry
