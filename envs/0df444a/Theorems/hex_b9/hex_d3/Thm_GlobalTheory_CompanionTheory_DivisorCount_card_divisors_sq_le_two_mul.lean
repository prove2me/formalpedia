-- Prove2me | Theorems.hex_b9.hex_d3.Thm_GlobalTheory_CompanionTheory_DivisorCount_card_divisors_sq_le_two_mul
-- name    : GlobalTheory.CompanionTheory.DivisorCount.card_divisors_sq_le_two_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:28:41.105153+00:00
-- url     : https://prove2.me/theorems/b9d35335-066f-46b9-9c9e-7db6ba68f7b5
-- title:
--   Divisor Count: card divisors sq le two mul
-- statement:
--   The Divisor Count construction uses the card divisors sq le two mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardDivisorsSqLeTwoMul.lean#L66-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CardDivisorsSqLeTwoMul.lean#L66-L68

import Mathlib
import Definitions.hex_7f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardDivisorsSqLeTwoMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DivisorCount

theorem GlobalTheory.CompanionTheory.DivisorCount.card_divisors_sq_le_two_mul (n : ℕ) :
    (((n ^ 2).divisors.card : ℕ) : ℝ) ≤ 2 * n := by sorry
