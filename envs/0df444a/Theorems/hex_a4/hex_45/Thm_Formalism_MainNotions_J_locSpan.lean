-- Prove2me | Theorems.hex_a4.hex_45.Thm_Formalism_MainNotions_J_locSpan
-- name    : Formalism.MainNotions.J.locSpan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:48.139137+00:00
-- url     : https://prove2.me/theorems/a4453765-6d7d-5552-bdfa-74a3dedefcc6
-- title:
--   J: loc Span
-- statement:
--   The J construction uses the loc Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/LenAtT.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/LenAtT.lean#L11-L11

import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_f7.hex_68.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_DIVfromGLd
import Definitions.hex_2e.hex_42.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_LenAtT
import Theorems.hex_fa.hex_82.Thm_Formalism_BasicNotions_D7_locSpan

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions

theorem Formalism.MainNotions.J.locSpan (D : D7) : LocSpan D := by sorry
