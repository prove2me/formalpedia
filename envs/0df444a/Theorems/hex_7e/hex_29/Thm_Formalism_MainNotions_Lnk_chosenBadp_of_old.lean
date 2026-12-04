-- Prove2me | Theorems.hex_7e.hex_29.Thm_Formalism_MainNotions_Lnk_chosenBadp_of_old
-- name    : Formalism.MainNotions.Lnk.chosenBadp_of_old
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T10:50:36.753583+00:00
-- url     : https://prove2.me/theorems/7e2946a7-322e-5d02-85cb-91cb4ba824b8
-- title:
--   Lnk: chosen Badp of old
-- statement:
--   The Lnk construction uses the chosen Badp of old property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LossesSmallShares.lean#L357-L433
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/LossesSmallShares.lean#L357-L433

import Definitions.hex_07.hex_00.Def_Formalism_SharpRestriction_GlobalSchurBounds_PrvFOfFamilyTheoremTiesEventualIncidenceTransport
import Definitions.hex_59.hex_03.Def_Formalism_SharpRestriction_GlobalSchurBounds_WeightVectorSmallSharesSeven
import Definitions.hex_3f.hex_94.Def_Formalism_SharpRestriction_GlobalSchurBounds_LossesSmallShares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Lnk
open Formalism.BasicNotions Formalism.D5 Formalism.FrobeniusOrbits Formalism.LFunctionChainParameters.LHost Formalism.RankGapBounds.WeightedMeanData Formalism.LFunctionChainParameters.WeightedSlopeBounds Formalism.LFunctionChainParameters.characterSumData Formalism.LFunctionChainParameters.ThickSetMeanBounds
  Formalism.LFunctionChainParameters.LErr Formalism.LFunctionChainParameters.LChain
variable {eps : ℝ}

theorem Formalism.MainNotions.Lnk.chosenBadp_of_old (Fm : FamP eps) (Cb : ℝ) (hCb : 0 ≤ Cb) (cTT : ChosenTT Fm) (cBad : ChosenBad Fm Cb) :
    ChosenBadp Fm := by sorry
