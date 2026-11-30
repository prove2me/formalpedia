-- Prove2me | Theorems.hex_6d.hex_db.Thm_Formalism_MainNotions_UnusedSlot80_LTE_val_zpow_sub_one
-- name    : Formalism.MainNotions.UnusedSlot80.LTE.val_zpow_sub_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T17:35:00.562666+00:00
-- url     : https://prove2.me/theorems/6ddbd333-b02e-4721-9156-e9cd545633c8
-- title:
--   LTE: val zpow sub one
-- statement:
--   The LTE construction uses the val zpow sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L168-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L168-L198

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

theorem Formalism.MainNotions.UnusedSlot80.LTE.val_zpow_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hv : v (p : K) = 1) {x : K}
    (hy : 1 ≤ v (x - 1)) {m : ℤ} (hm : m ≠ 0) :
    v (x ^ m - 1) = v (x - 1) + (padicValInt p m : WithTop ℚ) := by sorry
