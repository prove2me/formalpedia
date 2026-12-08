-- Prove2me | Theorems.hex_a5.hex_bd.Thm_Prove2MeMisereDominationGame_cycle_outcome
-- name    : Prove2MeMisereDominationGame.cycle_outcome
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:34.429174+00:00
-- url     : https://prove2.me/theorems/a5bdbdce-a180-5da1-bcc2-a19d240e69b2
-- title:
--   The first-player cycle outcome
-- statement:
--   For every cycle of length n≥3, the first player wins exactly when n is 4 or 8, or n≥13 and n is congruent to 1 modulo 4. [Original source](https://arxiv.org/html/2502.13118v4#S7) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/misere-domination-game/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/misere-domination-game/AUDIT.md)
-- source:
--   Brito–Marcilon–Martins–Sampaio, Question 2, path and cycle clause, https://arxiv.org/html/2502.13118v4#S7

import Definitions.hex_63.hex_7e.Def_Prove2MeMisereDominationGame

open Prove2MeMisereDominationGame

open scoped BigOperators

theorem Prove2MeMisereDominationGame.cycle_outcome (n : ℕ) (hn : 3 ≤ n) :
    wins n (cycleEdge n) ∅ ↔ n=4 ∨ n=8 ∨ (13 ≤ n ∧ n%4=1) := by sorry
