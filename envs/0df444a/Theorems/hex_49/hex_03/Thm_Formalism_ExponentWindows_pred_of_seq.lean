-- Prove2me | Theorems.hex_49.hex_03.Thm_Formalism_ExponentWindows_pred_of_seq
-- name    : Formalism.ExponentWindows.pred_of_seq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:22:18.537547+00:00
-- url     : https://prove2.me/theorems/49036a87-a050-4ff1-a1d8-74c2b3b88e82
-- title:
--   Exponent Windows: pred of seq
-- statement:
--   The Exponent Windows construction uses the pred of seq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L198-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L198-L230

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
variable {n j : ℕ}

theorem Formalism.ExponentWindows.pred_of_seq [NeZero n] (hj : 1 ≤ j) (b : ZMod n) (x : ℕ → ℕ) (hx0 : x 0 = 0)
    (hstep : ∀ m, x m + j ≤ x (m + 1) ∧ x (m + 1) ≤ x m + 3 * j + 1) (M : ℕ)
    (hM : ∀ m, x (m + M) = x m + n) (S : Finset (ZMod n))
    (hS : ∀ c, c ∈ S ↔ ∃ m, c = b + (x m : ZMod n)) (c : ZMod n) (hc : c ∈ S) :
    ∃ d : ℕ, j ≤ d ∧ d ≤ 3 * j + 1 ∧ c - (d : ZMod n) ∈ S ∧
      ∀ k : ℕ, 1 ≤ k → k < d → c - (k : ZMod n) ∉ S := by sorry
