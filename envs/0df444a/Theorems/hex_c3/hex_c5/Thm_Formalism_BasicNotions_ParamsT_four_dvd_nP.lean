-- Prove2me | Theorems.hex_c3.hex_c5.Thm_Formalism_BasicNotions_ParamsT_four_dvd_nP
-- name    : Formalism.BasicNotions.ParamsT.four_dvd_nP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T19:11:29.686785+00:00
-- url     : https://prove2.me/theorems/c3c5bfb9-c5bd-4bc6-b9e6-afe6346b1c38
-- title:
--   Params T: four dvd n P
-- statement:
--   The Params T construction uses the four dvd n P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsT.lean#L136-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsT.lean#L136-L137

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

theorem Formalism.BasicNotions.ParamsT.four_dvd_nP {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) : 4 ∣ T.nP := by sorry
