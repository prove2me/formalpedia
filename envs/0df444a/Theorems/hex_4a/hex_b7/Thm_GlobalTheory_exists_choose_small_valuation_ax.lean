-- Prove2me | Theorems.hex_4a.hex_b7.Thm_GlobalTheory_exists_choose_small_valuation_ax
-- name    : GlobalTheory.exists_choose_small_valuation_ax
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:20:24.802964+00:00
-- url     : https://prove2.me/theorems/4ab75b71-882f-5b28-bb7f-c2bd61b8b9df
-- title:
--   Global Theory: exists choose small valuation ax
-- statement:
--   The Global Theory construction uses the exists choose small valuation ax property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsChooseSmallPadicValAxInduction.lean#L25-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsChooseSmallPadicValAxInduction.lean#L25-L69

import Mathlib
import Definitions.hex_72.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsChooseSmallPadicValAxInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.exists_choose_small_valuation_ax : ∀ (p : ℕ), p.Prime → ∀ N : ℕ, 2 ≤ N →
    ∃ j e : ℕ, 0 < j ∧ j < N ∧ ¬ p ^ (e + 1) ∣ N.choose j ∧
  (e : ℚ) / ((N - j : ℕ) : ℚ) + (p : ℚ) / ((p : ℚ) - 1) ^ 2 * (1 - 1 / (p : ℚ) ^ Nat.log p (N - j)) ≤ (p : ℚ) / ((p : ℚ) - 1) ^ 2 * (1 - 1 / (p : ℚ) ^ Nat.log p N) := by sorry
