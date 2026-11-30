-- Prove2me | Theorems.hex_9b.hex_f4.Thm_Formalism_MainNotions_UnusedSlot80_LTE_val_pow_pk_sub_one
-- name    : Formalism.MainNotions.UnusedSlot80.LTE.val_pow_pk_sub_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T11:09:11.947901+00:00
-- url     : https://prove2.me/theorems/9bf48d79-bfb5-4da7-a7d6-60925630a704
-- title:
--   LTE: val pow pk sub one
-- statement:
--   The LTE construction uses the val pow pk sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L140-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L140-L149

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

theorem Formalism.MainNotions.UnusedSlot80.LTE.val_pow_pk_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hv : v (p : K) = 1) {x : K}
    (hy : 1 ≤ v (x - 1)) (k : ℕ) : v (x ^ (p ^ k) - 1) = v (x - 1) + (k : WithTop ℚ) := by sorry
