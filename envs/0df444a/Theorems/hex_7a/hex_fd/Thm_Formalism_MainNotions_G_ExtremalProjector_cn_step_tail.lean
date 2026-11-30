-- Prove2me | Theorems.hex_7a.hex_fd.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_step_tail
-- name    : Formalism.MainNotions.G.ExtremalProjector.cn_step_tail
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:32:48.767366+00:00
-- url     : https://prove2.me/theorems/7afdb52b-df7f-5725-886d-d283e5114f79
-- title:
--   Extremal Projector: cn step tail
-- statement:
--   The Extremal Projector construction uses the cn step tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnStepsTail.lean#L153-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnStepsTail.lean#L153-L157

import Definitions.hex_77.hex_11.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_RestPair
import Definitions.hex_06.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_TruncatedChains_CnStepsTail
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ExtremalProjector
open Formalism.MainNotions.G
variable {n : ℕ}

theorem Formalism.MainNotions.G.ExtremalProjector.cn_step_tail {l l' : List (Fin n × Fin n)} (h : Step n l l') (R : List (Fin n × Fin n)) :
    Step n (l ++ R) (l' ++ R) := by sorry
