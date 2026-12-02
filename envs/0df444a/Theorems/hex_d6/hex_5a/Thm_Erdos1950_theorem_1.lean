-- Prove2me | Theorems.hex_d6.hex_5a.Thm_Erdos1950_theorem_1
-- name    : Erdos1950.theorem_1
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-01T10:35:05.350156+00:00
-- url     : https://prove2.me/theorems/d65a6487-554b-5642-966c-6bba2afeeb5d
-- title:
--   Erdős: $f(n) > c\log\log n$ infinitely often
-- statement:
--   Let $f(n)$ be the number of pairs $(k,p)$ with $k\ge0$, $p$ prime and $2^k+p=n$. Then
--
--   1. $f$ is unbounded, i.e. $\limsup_{n\to\infty} f(n)=\infty$; and
--   2. there is a constant $c>0$ such that
--   $$f(n) > c\,\log\log n \quad\text{for infinitely many } n .$$
--
--   This is Theorem 1 of Erdős (1950), answering a question of Turán.
--
--   **Formalization Note** $\log$ is `Real.log`; for $n\le 2$ the quantity $\log\log n$ takes Lean's default values, which does not affect an "infinitely many" statement.
-- source:
--   P. Erdos, On integers of the form 2^k + p and some related problems, Summa Brasil. Math. 2, Fasc. 8 (1950), 113-123, https://www.renyi.hu/~p_erdos/1950-07.pdf p. 113, Theorem 1 (statement (2)); proof begins p. 114.

import Definitions.hex_41.hex_b5.Def_Erdos1950_Defs
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.Divisors

open Erdos1950

namespace Erdos1950
theorem theorem_1 :
    ¬ BddAbove (Set.range repCount) ∧
    ∃ c : ℝ, 0 < c ∧ {n : ℕ | c * Real.log (Real.log n) < repCount n}.Infinite := by sorry
end Erdos1950
