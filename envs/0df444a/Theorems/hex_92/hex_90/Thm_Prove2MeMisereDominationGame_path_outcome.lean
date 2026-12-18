-- Prove2me | Theorems.hex_92.hex_90.Thm_Prove2MeMisereDominationGame_path_outcome
-- name    : Prove2MeMisereDominationGame.path_outcome
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T06:16:51.168211+00:00
-- url     : https://prove2.me/theorems/9290d90d-2aaf-56cc-ae2c-bb80a44c503e
-- title:
--   The second-player path outcome
-- statement:
--   For every positive number n of path vertices, the second player wins exactly when n is 1 or 5 or n is congruent to 2 modulo 4. [Original source](https://arxiv.org/html/2502.13118v4#S7) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/misere-domination-game/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/misere-domination-game/AUDIT.md)
-- source:
--   Brito–Marcilon–Martins–Sampaio, Question 2, path and cycle clause, https://arxiv.org/html/2502.13118v4#S7

import Definitions.hex_63.hex_7e.Def_Prove2MeMisereDominationGame

open Prove2MeMisereDominationGame

open scoped BigOperators

theorem Prove2MeMisereDominationGame.path_outcome (n : ℕ) (hn : 1 ≤ n) :
    (¬ wins n (pathEdge n) ∅) ↔ n=1 ∨ n=5 ∨ n%4=2 := by sorry
