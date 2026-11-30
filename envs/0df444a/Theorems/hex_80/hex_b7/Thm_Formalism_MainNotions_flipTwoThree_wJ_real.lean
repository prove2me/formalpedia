-- Prove2me | Theorems.hex_80.hex_b7.Thm_Formalism_MainNotions_flipTwoThree_wJ_real
-- name    : Formalism.MainNotions.flipTwoThree.wJ_real
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T09:46:14.642402+00:00
-- url     : https://prove2.me/theorems/80b79110-017d-409f-ba25-ae69b3f4c99b
-- title:
--   flip Two Three: w J real
-- statement:
--   The flip Two Three construction uses the w J real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L144-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L144-L148

import Definitions.hex_10.hex_e6.Def_Formalism_SharpRestriction_GlobalSchurBounds_FlipTwoThree
import Definitions.hex_b3.hex_81.Def_Formalism_SharpRestriction_ParamsHeightRankConstant
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Formalism.BasicNotions Formalism.MainNotions

theorem Formalism.MainNotions.flipTwoThree.wJ_real (D : D7) (u : D.what₂.Word) (τ : D.what₂.Tau) (j : ℕ) (hj : j < D.R.m) :
    ((wJ D u τ j : ℚ) : ℝ) = wj D (j + 1) τ -
      ((D.R.k : ℝ) / 2 + (2 * ((j : ℝ) + 1) - 1) * ((D.R.t : ℝ) + 1) / 2) := by sorry
