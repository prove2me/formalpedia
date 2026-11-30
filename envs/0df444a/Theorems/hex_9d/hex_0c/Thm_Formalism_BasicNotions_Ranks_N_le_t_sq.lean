-- Prove2me | Theorems.hex_9d.hex_0c.Thm_Formalism_BasicNotions_Ranks_N_le_t_sq
-- name    : Formalism.BasicNotions.Ranks.N_le_t_sq
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:18:16.936887+00:00
-- url     : https://prove2.me/theorems/9d0c1669-79c6-5710-bcc5-0cb773fc9ba9
-- title:
--   Ranks: N le t sq
-- statement:
--   The Ranks construction uses the N le t sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/NFLeTwoMulTSq.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/NFLeTwoMulTSq.lean#L15-L21

import Definitions.hex_85.hex_4c.Def_Formalism_LocalRingCardinality_HeightBoundGeFourthPowerRank
import Definitions.hex_af.hex_6d.Def_Formalism_LocalRingCardinality_NFLeTwoMulTSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions

theorem Formalism.BasicNotions.Ranks.N_le_t_sq (R : Ranks) : R.N R.m ≤ R.t ^ 2 := by sorry
