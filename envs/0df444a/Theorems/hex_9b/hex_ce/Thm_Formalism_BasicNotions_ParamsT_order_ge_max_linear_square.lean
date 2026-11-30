-- Prove2me | Theorems.hex_9b.hex_ce.Thm_Formalism_BasicNotions_ParamsT_order_ge_max_linear_square
-- name    : Formalism.BasicNotions.ParamsT.order_ge_max_linear_square
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T00:34:45.768828+00:00
-- url     : https://prove2.me/theorems/9bcec95c-28dd-5683-8347-e2a392e05dec
-- title:
--   Params T: order ge max linear square
-- statement:
--   The Params T construction uses the order ge max linear square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsT.lean#L114-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParamsT.lean#L114-L116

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

theorem Formalism.BasicNotions.ParamsT.order_ge_max_linear_square {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} (T : ParamsT D L P) :
    4 * T.Dp + 4 ≤ T.TO ∧ T.Dp ^ 2 ≤ T.TO := by sorry
