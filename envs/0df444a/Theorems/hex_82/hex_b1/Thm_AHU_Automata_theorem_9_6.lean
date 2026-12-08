-- Prove2me | Theorems.hex_82.hex_b1.Thm_AHU_Automata_theorem_9_6
-- name    : AHU.Automata.theorem_9_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T12:54:14.682821+00:00
-- url     : https://prove2.me/theorems/82b11ce7-def1-5b16-9536-34eec6a58646
-- title:
--   Theorem 9.6 — Algorithm 9.2 computes the failure function
-- statement:
--   Let $y=b_1b_2\cdots b_l$, $l\ge1$, be a pattern over a finite alphabet. Then Algorithm 9.2 computes $f$: for every $j$ with $1\le j\le l$, the value $f(j)$ produced by the program of Fig. 9.14 is the largest $s<j$ such that $b_1\cdots b_s$ is a suffix of $b_1\cdots b_j$ ($0$ if there is no such $s\ge1$).
--
--   Differences from the source:
--   - encoding: the while loop of line 4 (Fig. 9.14) run until its condition fails → the loop run with a step budget of j iterations (algorithm_9_2_while); reason: the loop executes at most j − 2 times (i starts at f(j − 1) ≤ j − 2 and strictly decreases), so the budget never binds and the program's output is unchanged
-- source:
--   Aho, Hopcroft & Ullman, The Design and Analysis of Computer Algorithms (1974), Theorem 9.6, p. 333

import Mathlib
import Definitions.hex_03.hex_80.Def_AHU_Automata_FailureFunction

namespace AHU.Automata

/-- **Theorem 9.6** (Aho, Hopcroft & Ullman 1974, p. 333): Algorithm 9.2 computes `f`.  For every
pattern `y = b₁⋯b_l` with `l ≥ 1` over a finite alphabet, the table produced by Algorithm 9.2
agrees with the failure function at every `j`, `1 ≤ j ≤ l`. -/
theorem theorem_9_6 {I : Type} [Fintype I] [DecidableEq I] (y : List I) (hy : 1 ≤ y.length) :
    ∀ j : ℕ, 1 ≤ j → j ≤ y.length → algorithm_9_2 y j = failure y j := by sorry

end AHU.Automata
