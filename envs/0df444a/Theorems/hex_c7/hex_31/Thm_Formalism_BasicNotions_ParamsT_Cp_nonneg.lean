-- Prove2me | Theorems.hex_c7.hex_31.Thm_Formalism_BasicNotions_ParamsT_Cp_nonneg
-- name    : Formalism.BasicNotions.ParamsT.Cp_nonneg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T19:37:23.794478+00:00
-- url     : https://prove2.me/theorems/c7316580-bc74-52c7-a0b0-60668c315d40
-- title:
--   Params T: Cp nonneg
-- statement:
--   The Params T construction uses the Cp nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsT.lean#L111-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsT.lean#L111-L112

import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_42.hex_d5.Def_Formalism_LocalRingCardinality_DataParamsT
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField LevelStarExponents

theorem Formalism.BasicNotions.ParamsT.Cp_nonneg {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) : 0 ≤ T.Cp := by sorry
