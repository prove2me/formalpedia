-- Prove2me | Theorems.hex_b6.hex_76.Thm_Erdos1950_theorem_2
-- name    : Erdos1950.theorem_2
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:35:16.360046+00:00
-- url     : https://prove2.me/theorems/b676bcb0-355a-57c3-a66e-f7ef5dacf865
-- title:
--   Erdős: bounded moments of $f(n)$
-- statement:
--   Let $f(n)$ be the number of pairs $(k,p)$ with $k\ge0$, $p$ prime and $2^k+p=n$. For every natural number $k$ there is a constant $C$ such that for every natural number $x$,
--   $$\sum_{n=1}^{x} f(n)^k \ \le\ C\,x .$$
--
--   Equivalently $\limsup_{x\to\infty}\frac1x\sum_{n\le x} f(n)^k<\infty$, which is Theorem 2 of Erdős (1950); for $k=2$ it is Romanoff's estimate (1).
-- source:
--   P. Erdos, On integers of the form 2^k + p and some related problems, Summa Brasil. Math. 2, Fasc. 8 (1950), 113-123, https://www.renyi.hu/~p_erdos/1950-07.pdf p. 113, Theorem 2 (statement (3)); proof ends p. 119.

import Definitions.hex_41.hex_b5.Def_Erdos1950_Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors

open Erdos1950

namespace Erdos1950
theorem theorem_2 (k : ℕ) :
    ∃ C : ℝ, ∀ x : ℕ, (∑ n ∈ Finset.Icc 1 x, ((repCount n : ℝ) ^ k)) ≤ C * x := by sorry
end Erdos1950
