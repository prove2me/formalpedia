-- Prove2me | Theorems.hex_c7.hex_0e.Thm_Formalism_MainNotions_UnusedSlot80_LTE_geom_expand
-- name    : Formalism.MainNotions.UnusedSlot80.LTE.geom_expand
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:09:58.868375+00:00
-- url     : https://prove2.me/theorems/c70ea1f6-7d50-4e3f-b770-28e8bc413082
-- title:
--   LTE: geom expand
-- statement:
--   The LTE construction uses the geom expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L71-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L71-L79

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

theorem Formalism.MainNotions.UnusedSlot80.LTE.geom_expand (x : K) (k : ℕ) :
    ∑ j ∈ Finset.range k, x ^ j =
      (k : K) + (x - 1) * ∑ j ∈ Finset.range k, ∑ i ∈ Finset.range j, x ^ i := by sorry
