-- Prove2me | Theorems.hex_c7.hex_97.Thm_rademacher_sqrt2_at_most_eight
-- name    : rademacher_sqrt2_at_most_eight
-- status  : Proved
-- author  : @Gonçalo Perdigão
-- created : 2026-12-01T11:27:58.617838+00:00
-- url     : https://prove2.me/theorems/c7970e8c-80ed-5544-a132-6bb39944002e
-- title:
--   Rademacher sums: the $1/8$ upper-tail bound for at most eight signs
-- statement:
--   Let $0 \le n \le 8$ and let $a_1,\ldots,a_n$ be real weights with
--   $\sum_i a_i^2=1$. If $\varepsilon_i$ are independent uniform signs, then
--   $$
--   \Pr\!\left[\sum_i a_i\varepsilon_i>\sqrt 2\right]\le \frac18.
--   $$
--   The Lean statement expresses the probability as a count over the $2^n$
--   equally likely sign vectors. This is the finite-dimensional case at
--   $x=\sqrt 2$ of Hollom and Portier's upper-tail conjecture, also listed as
--   [QED-E187](https://prove2.me/theorems/d5f6b80f-1d07-5c18-9c26-03b7165e6bda). Three equal nonzero weights give the sharp value $1/8$.
-- source:
--   Hollom and Portier, Tight Anti-Concentration of Rademacher Sums, concluding remarks on the conjectured upper tail, https://arxiv.org/html/2306.07811#S6

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

theorem rademacher_sqrt2_at_most_eight (n : ℕ) (hn : n ≤ 8) (a : Fin n → ℝ)
    (ha : ∑ i, a i ^ 2 = 1) :
    ((Finset.univ : Finset (Fin n → Bool)).filter
      (fun e => Real.sqrt 2 < ∑ i, a i * (if e i then (1 : ℝ) else -1))).card * 8 ≤ 2 ^ n := by sorry
