-- Prove2me | Theorems.hex_95.hex_22.Thm_Formalism_IndefR_Fin_splitLinF
-- name    : Formalism.IndefR.Fin.splitLinF
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-05T20:01:24.789486+00:00
-- url     : https://prove2.me/theorems/952218a5-bbdb-58bd-b64b-8cf8afe60d7b
-- title:
--   Fin: split Lin F
-- statement:
--   The Fin construction uses the split Lin F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SplitLinF.lean#L5-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FinitePlaces/SplitLinF.lean#L5-L5

import Definitions.hex_c4.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLin
import Definitions.hex_77.hex_24.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitLinF
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.IndefR Formalism.IndefR.Fin

theorem Formalism.IndefR.Fin.splitLinF (D : Formalism.BasicNotions.D7) : SplitLin D := by sorry
