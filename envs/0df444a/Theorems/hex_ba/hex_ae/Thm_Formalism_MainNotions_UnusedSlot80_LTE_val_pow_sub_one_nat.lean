-- Prove2me | Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_UnusedSlot80_LTE_val_pow_sub_one_nat
-- name    : Formalism.MainNotions.UnusedSlot80.LTE.val_pow_sub_one_nat
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:09:10.815992+00:00
-- url     : https://prove2.me/theorems/baaeabbf-3bfe-4f74-b439-c8827391501a
-- title:
--   LTE: val pow sub one nat
-- statement:
--   The LTE construction uses the val pow sub one nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L151-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L151-L166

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

theorem Formalism.MainNotions.UnusedSlot80.LTE.val_pow_sub_one_nat {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hv : v (p : K) = 1) {x : K}
    (hy : 1 ≤ v (x - 1)) {m : ℕ} (hm : m ≠ 0) :
    v (x ^ m - 1) = v (x - 1) + (padicValNat p m : WithTop ℚ) := by sorry
