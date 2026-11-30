-- Prove2me | Theorems.hex_69.hex_16.Thm_Formalism_MainNotions_G_ExtremalProjector_cn_steps_tail
-- name    : Formalism.MainNotions.G.ExtremalProjector.cn_steps_tail
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:56:21.105656+00:00
-- url     : https://prove2.me/theorems/6916d79e-843f-451a-8794-d242af7d7569
-- title:
--   Extremal Projector: cn steps tail
-- statement:
--   The Extremal Projector construction uses the cn steps tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnStepsTail.lean#L159-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/TruncatedChains/CnStepsTail.lean#L159-L163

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

theorem Formalism.MainNotions.G.ExtremalProjector.cn_steps_tail {l l' : List (Fin n × Fin n)} (h : Steps n l l') (R : List (Fin n × Fin n)) :
    Steps n (l ++ R) (l' ++ R) := by sorry
