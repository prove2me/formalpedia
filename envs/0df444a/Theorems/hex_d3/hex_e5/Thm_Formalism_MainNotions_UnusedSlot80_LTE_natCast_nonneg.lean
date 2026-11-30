-- Prove2me | Theorems.hex_d3.hex_e5.Thm_Formalism_MainNotions_UnusedSlot80_LTE_natCast_nonneg
-- name    : Formalism.MainNotions.UnusedSlot80.LTE.natCast_nonneg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:09:52.311353+00:00
-- url     : https://prove2.me/theorems/d3e52a0c-9858-4719-a30b-b8acd3e38cd1
-- title:
--   LTE: nat Cast nonneg
-- statement:
--   The LTE construction uses the nat Cast nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L7-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L7-L12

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

theorem Formalism.MainNotions.UnusedSlot80.LTE.natCast_nonneg (n : ℕ) : 0 ≤ v (n : K) := by sorry
