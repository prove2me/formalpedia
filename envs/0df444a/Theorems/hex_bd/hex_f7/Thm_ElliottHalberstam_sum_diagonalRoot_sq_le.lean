-- Prove2me | Theorems.hex_bd.hex_f7.Thm_ElliottHalberstam_sum_diagonalRoot_sq_le
-- name    : ElliottHalberstam.sum_diagonalRoot_sq_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T20:22:14.89054+00:00
-- url     : https://prove2.me/theorems/bdf7bf07-7c4f-56cb-af7a-a98939c8b5df
-- title:
--   Cauchy–Schwarz with reciprocal totients, followed by the large sieve
-- statement:
--   Cauchy–Schwarz with reciprocal totients, followed by the large sieve.
--
--   _Role:_ part of the structural study of the Elliott–Halberstam conjecture (reformulations and reductions; the conjecture itself is open). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/ElliottHalberstam/ElliottHalberstam/CharacterDiagonal.lean#L179-L205

import Mathlib
import Definitions.hex_d6.hex_79.Def_EH_CharacterDiagonal

open Finset ArithmeticFunction
open scoped Classical
open ElliottHalberstam

theorem ElliottHalberstam.sum_diagonalRoot_sq_le {x : ℝ} (hx : 2 < x) (D Q : ℕ) (hQ : (Q : ℝ) ≤ x) :
    (∑ q ∈ Icc 1 Q, diagonalRoot x D q) ^ 2 ≤
      192 * x * (Real.log x ^ 7 * (8 * x / (max 1 D : ℕ) + 20 * Q)) := by sorry
