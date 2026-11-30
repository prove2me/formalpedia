-- Prove2me | Theorems.hex_72.hex_66.Thm_Formalism_ExponentWindows_exists_cut_set
-- name    : Formalism.ExponentWindows.exists_cut_set
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T19:20:01.510516+00:00
-- url     : https://prove2.me/theorems/72661ab2-459a-5b6d-97cd-29579f2a6a55
-- title:
--   Exponent Windows: exists cut set
-- statement:
--   The Exponent Windows construction uses the exists cut set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L340-L423
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/CutPlace.lean#L340-L423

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
variable {n j : ℕ} [NeZero n] {thick : ZMod n → Prop} [DecidablePred thick]

theorem Formalism.ExponentWindows.exists_cut_set (hj : 1 ≤ j) (hn : j + 1 ≤ n)
    (H : ∀ a : ZMod n, thick a → ∀ k : ℕ, 1 ≤ k → k ≤ j → thick (a - k) →
      ∀ k' : ℕ, 1 ≤ k' → k' ≤ j → ¬ thick (a - k - k')) :
    ∃ S : Finset (ZMod n), S.Nonempty ∧
      (∀ c ∈ S, ∀ k : ℕ, 1 ≤ k → k ≤ j → ¬ thick (c + k)) ∧
      (∀ e, thick e → (∀ k : ℕ, 1 ≤ k → k ≤ j → ¬ thick (e + k)) → e ∈ S) ∧
      (∀ c ∈ S, ∃ d : ℕ, j ≤ d ∧ d ≤ 3 * j + 1 ∧ c - (d : ZMod n) ∈ S ∧
        ∀ k : ℕ, 1 ≤ k → k < d → c - (k : ZMod n) ∉ S) := by sorry
