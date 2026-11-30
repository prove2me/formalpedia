-- Prove2me | Theorems.hex_86.hex_9c.Thm_Formalism_MainNotions_Closed_withTw
-- name    : Formalism.MainNotions.Closed.withTw
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:01.623995+00:00
-- url     : https://prove2.me/theorems/869ca48b-1f89-588f-8688-b73d2023bbb3
-- title:
--   Closed: with Tw
-- statement:
--   The Closed construction uses the with Tw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/MuTuOfTuSize.lean#L20-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/MuTuOfTuSize.lean#L20-L25

import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_a1.hex_21.Def_Formalism_SharpRestriction_AdmissibleParameterJoins
import Definitions.hex_1f.hex_c1.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_SumLogPrimeFactorsLe
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_6e.hex_a6.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PChain
import Definitions.hex_4e.hex_4a.Def_Formalism_SharpRestriction_MuTuOfTuSize
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions

theorem Formalism.MainNotions.Closed.withTw {𝒞 : FamClass} {P : ∀ {eps : ℝ}, FamP eps → ℝ → Prop} (h : Closed 𝒞 P) :
    Closed (WithTw 𝒞) P := by sorry
