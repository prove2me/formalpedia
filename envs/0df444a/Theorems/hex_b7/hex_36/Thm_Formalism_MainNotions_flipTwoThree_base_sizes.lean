-- Prove2me | Theorems.hex_b7.hex_36.Thm_Formalism_MainNotions_flipTwoThree_base_sizes
-- name    : Formalism.MainNotions.flipTwoThree.base_sizes
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:51:13.417783+00:00
-- url     : https://prove2.me/theorems/b7365ffb-7abc-4b39-9c54-8ebb910eb053
-- title:
--   flip Two Three: base sizes
-- statement:
--   The flip Two Three construction uses the base sizes property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L78-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/SevenLogLeLOfPowerBound.lean#L78-L122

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

theorem Formalism.MainNotions.flipTwoThree.base_sizes {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) :
    (D.R.N D.R.m : ℝ) * (D.R.m : ℝ) ^ 12 ≤ L.sc.w'' D.R.n ∧ L.etaSz ≤ L.sc.w'' D.R.n ∧
    L.Sc ≤ L.sc.w'' D.R.n ∧ (D.R.m : ℝ) * D.R.t ≤ L.sc.w'' D.R.n ∧
    L.sc.b' = L.sc.x * D.R.n * L.sc.w'' D.R.n ∧ 1 ≤ L.etaSz ∧ 0 < L.sc.b' := by sorry
