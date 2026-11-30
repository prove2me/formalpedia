-- Prove2me | Theorems.hex_7e.hex_56.Thm_GlobalTheory_K5_Basic_exists_eq_prime_pow_mul_not_dvd_completedLaurent
-- name    : GlobalTheory.K5.Basic.exists_eq_prime_pow_mul_not_dvd_completedLaurent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:00:50.849333+00:00
-- url     : https://prove2.me/theorems/7e56e4a3-a8af-41fd-8ffa-71a2b783b2d2
-- title:
--   Basic: exists eq prime pow mul not dvd completed Laurent
-- statement:
--   The Basic construction uses the exists eq prime pow mul not dvd completed Laurent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqPrimePowMulNotDvdCompletedLaurent.lean#L23-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEqPrimePowMulNotDvdCompletedLaurent.lean#L23-L30

import Mathlib
import Definitions.hex_1c.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IntegralLocallyConstCochainModPow
import Definitions.hex_19.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEqPrimePowMulNotDvdCompletedLaurent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.K5
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.Basic

theorem GlobalTheory.K5.Basic.exists_eq_prime_pow_mul_not_dvd_completedLaurent : ∀ (p : ℕ) [Fact p.Prime], ∀ x : O0 p, x ≠ 0 →
    ∃ (k : ℕ) (y : O0 p), x = (p : O0 p) ^ k * y ∧ ¬ (p : O0 p) ∣ y := by sorry
