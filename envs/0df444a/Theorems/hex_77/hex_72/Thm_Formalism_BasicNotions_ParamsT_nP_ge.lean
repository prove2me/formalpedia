-- Prove2me | Theorems.hex_77.hex_72.Thm_Formalism_BasicNotions_ParamsT_nP_ge
-- name    : Formalism.BasicNotions.ParamsT.nP_ge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:15:05.403397+00:00
-- url     : https://prove2.me/theorems/7772e5ce-6bd1-5a58-a4e1-6155da719016
-- title:
--   Params T: n P ge
-- statement:
--   The Params T construction uses the n P ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsT.lean#L133-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsT.lean#L133-L134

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

theorem Formalism.BasicNotions.ParamsT.nP_ge {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) :
    8 * D.R.f * D.R.r + 4 ≤ T.nP := by sorry
