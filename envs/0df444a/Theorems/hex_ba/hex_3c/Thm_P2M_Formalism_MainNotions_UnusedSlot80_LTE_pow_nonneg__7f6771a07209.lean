-- Prove2me | Theorems.hex_ba.hex_3c.Thm_P2M_Formalism_MainNotions_UnusedSlot80_LTE_pow_nonneg__7f6771a07209
-- name    : P2M_Formalism_MainNotions_UnusedSlot80_LTE_pow_nonneg__7f6771a07209
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:24:11.410913+00:00
-- url     : https://prove2.me/theorems/ba3cf890-dffe-4f43-b6fb-283347135398
-- title:
--   P2 M Formalism Main Notions Unused Slot80 LTE pow nonneg  7f6771a07209: P2 M Formalism Main Notions Unused Slot80 LTE pow nonneg  7f6771a07209
-- statement:
--   The P2 M Formalism Main Notions Unused Slot80 LTE pow nonneg  7f6771a07209 construction uses the P2 M Formalism Main Notions Unused Slot80 LTE pow nonneg  7f6771a07209 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/NatCastEqZeroOfNotDvd.lean#L45-L47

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

theorem P2M_Formalism_MainNotions_UnusedSlot80_LTE_pow_nonneg__7f6771a07209 {x : K} (hx : 0 ≤ v x) (k : ℕ) : 0 ≤ v (x ^ k) := by sorry

alias «Formalism».«MainNotions».«UnusedSlot80».«LTE».«pow_nonneg'» := P2M_Formalism_MainNotions_UnusedSlot80_LTE_pow_nonneg__7f6771a07209
