-- Prove2me | Theorems.hex_8a.hex_68.Thm_Formalism_MainNotions_flipTwoThree_nums_small
-- name    : Formalism.MainNotions.flipTwoThree.nums_small
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:30:32.247946+00:00
-- url     : https://prove2.me/theorems/8a683f73-f298-5e71-a6cd-9982f74a1cda
-- title:
--   flip Two Three: nums small
-- statement:
--   The flip Two Three construction uses the nums small property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L502-L524
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L502-L524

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

theorem Formalism.MainNotions.flipTwoThree.nums_small {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) (hn3 : (3 : ℝ) ≤ D.R.n) :
    1 ≤ L.Sc ∧ L.Sc + L.etaSz + D.R.m * D.R.t ≤ L.sc.b' / L.sc.x := by sorry
