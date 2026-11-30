-- Prove2me | Theorems.hex_68.hex_04.Thm_Formalism_MainNotions_flipOneThree_Pf_dimHar_comm
-- name    : Formalism.MainNotions.flipOneThree.Pf.dimHar_comm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:07:19.172744+00:00
-- url     : https://prove2.me/theorems/68049b63-e7f1-5fa1-8ff0-de70745d387e
-- title:
--   Pf: dim Har comm
-- statement:
--   The Pf construction uses the dim Har comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FinrankLetter.lean#L45-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FinrankLetter.lean#L45-L48

import Definitions.hex_e3.hex_0e.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankTensor
import Definitions.hex_17.hex_a6.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FinrankLetter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.dimHar_comm (k A B : ℕ) : dimHar k A B = dimHar k B A := by sorry
