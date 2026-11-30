-- Prove2me | Theorems.hex_da.hex_be.Thm_Formalism_BasicNotions_Ranks_NF_le_two_mul_t_sq
-- name    : Formalism.BasicNotions.Ranks.NF_le_two_mul_t_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:35:08.971802+00:00
-- url     : https://prove2.me/theorems/dabe13eb-59c2-5bf1-80b8-0a07fb2da893
-- title:
--   Ranks: NF le two mul t sq
-- statement:
--   The Ranks construction uses the NF le two mul t sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/NFLeTwoMulTSq.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/NFLeTwoMulTSq.lean#L23-L24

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

theorem Formalism.BasicNotions.Ranks.NF_le_two_mul_t_sq (R : Ranks) : R.NF ≤ 2 * R.t ^ 2 := by sorry
