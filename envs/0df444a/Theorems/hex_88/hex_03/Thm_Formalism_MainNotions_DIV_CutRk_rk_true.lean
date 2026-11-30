-- Prove2me | Theorems.hex_88.hex_03.Thm_Formalism_MainNotions_DIV_CutRk_rk_true
-- name    : Formalism.MainNotions.DIV.CutRk.rk_true
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:18:48.385988+00:00
-- url     : https://prove2.me/theorems/88035b10-a695-5f12-aa31-d24343a64773
-- title:
--   Cut Rk: rk true
-- statement:
--   The Cut Rk construction uses the rk true property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/RankInputOfDualBound.lean#L6-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/ChainOperators/RankInputOfDualBound.lean#L6-L50

import Mathlib
import Definitions.hex_fc.hex_ae.Def_Formalism_SharpRestriction_Divisibility_RankTruncation_RkLemmaBridge
import Definitions.hex_95.hex_ba.Def_Formalism_SharpRestriction_Divisibility_ChainOperators_RankInputOfDualBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.CutRk

theorem Formalism.MainNotions.DIV.CutRk.rk_true : ConditionalKappaBounds.Rk.RkProp := by sorry
