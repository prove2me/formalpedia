-- Prove2me | Theorems.hex_4a.hex_98.Thm_Formalism_MainNotions_UnusedSlot80_LTE_intCast_nonneg
-- name    : Formalism.MainNotions.UnusedSlot80.LTE.intCast_nonneg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:09:25.054508+00:00
-- url     : https://prove2.me/theorems/4a98ad35-7dcb-4be4-a4f6-1bbdea0743d6
-- title:
--   LTE: int Cast nonneg
-- statement:
--   The LTE construction uses the int Cast nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L14-L17

import Mathlib
import Definitions.hex_9a.hex_cb.Def_Formalism_SharpRestriction_LevelLetterCocycles_NatCastEqZeroOfNotDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.LTE
variable {K : Type*} [Field K] (v : AddValuation K (WithTop ℚ))

theorem Formalism.MainNotions.UnusedSlot80.LTE.intCast_nonneg (m : ℤ) : 0 ≤ v (m : K) := by sorry
