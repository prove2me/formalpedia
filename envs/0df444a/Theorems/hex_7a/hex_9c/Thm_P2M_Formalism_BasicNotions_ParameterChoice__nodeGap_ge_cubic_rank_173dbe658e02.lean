-- Prove2me | Theorems.hex_7a.hex_9c.Thm_P2M_Formalism_BasicNotions_ParameterChoice__nodeGap_ge_cubic_rank_173dbe658e02
-- name    : P2M_Formalism_BasicNotions_ParameterChoice__nodeGap_ge_cubic_rank_173dbe658e02
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:57:09.127002+00:00
-- url     : https://prove2.me/theorems/7a9ce64d-463e-5fae-a3bd-ec7e111e3637
-- title:
--   P2 M Formalism Basic Notions Parameter Choice  node Gap ge cubic rank 173dbe658e02: P2 M Formalism Basic Notions Parameter Choice  node Gap ge cubic rank 173dbe658e02
-- statement:
--   The P2 M Formalism Basic Notions Parameter Choice  node Gap ge cubic rank 173dbe658e02 construction uses the P2 M Formalism Basic Notions Parameter Choice  node Gap ge cubic rank 173dbe658e02 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/HeightBoundGeFourthPowerRank.lean#L89-L91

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

theorem P2M_Formalism_BasicNotions_ParameterChoice__nodeGap_ge_cubic_rank_173dbe658e02 {D : D7} {L : SizeData₂ D} (P : ParameterChoice' D L) :
    D.NodeGap (4 * (D.R.N D.R.m : ℝ) ^ 3 + 2 * D.R.t + 6) := by sorry

alias «Formalism».«BasicNotions».«ParameterChoice'».«nodeGap_ge_cubic_rank» := P2M_Formalism_BasicNotions_ParameterChoice__nodeGap_ge_cubic_rank_173dbe658e02
