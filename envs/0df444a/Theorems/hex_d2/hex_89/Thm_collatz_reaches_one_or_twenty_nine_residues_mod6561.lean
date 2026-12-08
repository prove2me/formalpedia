-- Prove2me | Theorems.hex_d2.hex_89.Thm_collatz_reaches_one_or_twenty_nine_residues_mod6561
-- name    : collatz_reaches_one_or_twenty_nine_residues_mod6561
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T19:35:20.463133+00:00
-- url     : https://prove2.me/theorems/d2896080-b466-507f-b7e1-3b8f038e7841
-- title:
--   Every positive Collatz orbit reaches one or one of 29 residue classes modulo 6561
-- statement:
--   For every positive starting value, some ordinary Collatz iterate is one or belongs to one of the 29 listed residue classes modulo $6561$. All listed residues are congruent to $20$ modulo $27$. Their union is a forward sufficient set for proving the Collatz conjecture.
-- source:
--   Finite refinement of Theorem 6.4 and the cycle-graph criterion in Proposition 6.5 of Keenan Monks, Kenneth G. Monks, Kenneth M. Monks, and Maria Monks, Strongly sufficient sets and the distribution of arithmetic sequences in the 3x+1 graph, https://arxiv.org/abs/1204.3904. An exact weighted-graph search supplies the certificate modulo 6561.

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Mathlib.Logic.Function.Iterate

theorem collatz_reaches_one_or_twenty_nine_residues_mod6561 (n : ℕ) (hn : 0 < n) :
    ∃ t : ℕ, collatzStep^[t] n=1 ∨
      collatzStep^[t] n%6561 ∈ ([182, 263, 506, 668, 911, 992, 1154, 1640, 2180, 2369, 2450, 2693, 2855, 3098, 3179, 3584, 3827, 4070, 4313, 4556, 5042, 5285, 5366, 5528, 5609, 6014, 6095, 6500, 6554] : List ℕ) := by sorry
