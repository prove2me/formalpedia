-- Prove2me | Theorems.hex_98.hex_dc.Thm_Formalism_ExponentWindows_exists_end
-- name    : Formalism.ExponentWindows.exists_end
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T19:15:11.26781+00:00
-- url     : https://prove2.me/theorems/98dca370-66c5-546e-8be8-57c8b64922a5
-- title:
--   Exponent Windows: exists end
-- statement:
--   The Exponent Windows construction uses the exists end property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L238-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L238-L252

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_8c.hex_65.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_CutPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.ExponentWindows
variable {n j : ℕ} [NeZero n] {thick : ZMod n → Prop}

theorem Formalism.ExponentWindows.exists_end (H : ∀ a : ZMod n, thick a → ∀ k : ℕ, 1 ≤ k → k ≤ j → thick (a - k) →
      ∀ k' : ℕ, 1 ≤ k' → k' ≤ j → ¬ thick (a - k - k'))
    (t : ZMod n) (ht : thick t) :
    ∃ k : ℕ, k ≤ j ∧ thick (t + k) ∧ ∀ k' : ℕ, 1 ≤ k' → k' ≤ j → ¬ thick (t + k + k') := by sorry
