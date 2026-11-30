-- Prove2me | Theorems.hex_88.hex_58.Thm_Formalism_BasicNotions_ParamsT_t_ge_fourth_power_rank
-- name    : Formalism.BasicNotions.ParamsT.t_ge_fourth_power_rank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:02:23.338904+00:00
-- url     : https://prove2.me/theorems/8858b4d2-831d-58b8-9c75-9303c4a29175
-- title:
--   Params T: t ge fourth power rank
-- statement:
--   The Params T construction uses the t ge fourth power rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L13-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L13-L35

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

theorem Formalism.BasicNotions.ParamsT.t_ge_fourth_power_rank {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) :
    128 * D.R.r ^ 4 ≤ D.R.t := by sorry
