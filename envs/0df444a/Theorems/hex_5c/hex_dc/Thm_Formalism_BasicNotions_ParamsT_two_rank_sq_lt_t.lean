-- Prove2me | Theorems.hex_5c.hex_dc.Thm_Formalism_BasicNotions_ParamsT_two_rank_sq_lt_t
-- name    : Formalism.BasicNotions.ParamsT.two_rank_sq_lt_t
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T03:29:19.743846+00:00
-- url     : https://prove2.me/theorems/5cdce29a-fe75-47a9-8df8-9c631f17ba29
-- title:
--   Params T: two rank sq lt t
-- statement:
--   The Params T construction uses the two rank sq lt t property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L50-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L50-L55

import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions

theorem Formalism.BasicNotions.ParamsT.two_rank_sq_lt_t {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) (hr : 0 < D.R.r) :
    2 * D.R.r ^ 2 + 2 < D.R.t := by sorry
