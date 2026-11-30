-- Prove2me | Theorems.hex_77.hex_8e.Thm_GlobalTheory_lseriesSquares_term
-- name    : GlobalTheory.lseriesSquares_term
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:16.760433+00:00
-- url     : https://prove2.me/theorems/778eee17-6732-563c-89b0-28f0f46d169e
-- title:
--   Global Theory: lseries Squares term
-- statement:
--   The Global Theory construction uses the lseries Squares term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LseriesSquaresEq.lean#L6-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LseriesSquaresEq.lean#L6-L20

import Mathlib
import Definitions.hex_b1.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LseriesSquaresEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex Filter Topology
open GlobalTheory

theorem GlobalTheory.lseriesSquares_term (e : ℕ) (c : ℕ → ℂ) (s : ℝ) (he : 1 ≤ e) (d : ℕ) :
    LSeries.term (fun n : ℕ => if Nat.sqrt n * Nat.sqrt n = n then
        c (Nat.sqrt n) * (Nat.sqrt n : ℂ) ^ (3 * e - 1) else 0) (((2 * (e : ℝ) + s : ℝ)) : ℂ) (d * d)
      = LSeries.term c ((e + 1 : ℕ) + 2 * s) d := by sorry
