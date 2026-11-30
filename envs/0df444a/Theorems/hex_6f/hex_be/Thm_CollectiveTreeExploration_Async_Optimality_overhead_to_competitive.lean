-- Prove2me | Theorems.hex_6f.hex_be.Thm_CollectiveTreeExploration_Async_Optimality_overhead_to_competitive
-- name    : CollectiveTreeExploration.Async.Optimality.overhead_to_competitive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T20:27:51.780145+00:00
-- url     : https://prove2.me/theorems/6fbe6685-f4d7-5a55-92ac-9e7ca5903cb8
-- title:
--   Overhead $(a,b)$ with $a<1/(w2^{w+1})$ gives a $(16b+11)$-competitive width-$w$ traversal algorithm
-- statement:
--   Let $w\ge 1$ be an integer and let $a,b$ be reals with $b\ge 0$ and
--   $$a<\frac{1}{w\,2^{2w+2}}.$$
--   Suppose $x(\cdot)$ is a deterministic fractional tree traversal algorithm, defined on all well-formed instances, with $(a,b)$ overhead, i.e. $\mathrm{Cost}(x)\le a\mathcal L+bD$ on every instance whose underlying tree has $\mathcal L$ nodes and depth $D$. Then there is a deterministic fractional tree traversal algorithm $z(\cdot)$ for width-$w$ instances which is $(16b+11)$-competitive:
--   $$\mathrm{Cost}(z)\le (16b+11)\,D$$
--   on every well-formed instance of width at most $w$ and depth $D$.
--
--   This is the main technical step of the lower bound: a tiny coefficient on the number of nodes can be removed at the price of restricting the width, which turns an overhead guarantee into a genuine competitive ratio for layered tree traversal.
--
--   **Formalization Note** The source states the result with $a<1/(w2^{w+1})$ and constant $16b+3$, under a without-loss-of-generality assumption that no leaf carrying zero mass of the new algorithm is ever forked. Removing that assumption rigorously (by replaying postponed forks) temporarily doubles the width, whence the condition $a<1/(w2^{2w+2})$; the constant $16b+11$ absorbs an additive $O(1)$ term (non-empty instances have $D\ge 1$). The conclusion is used only up to constants.
-- source:
--   Cosson–Massoulié, 'Asynchronous Collective Tree Exploration: Communication Meets Randomness' (2025), §5.1 Proposition 5.3 (p. 10) and its proof in §5.2 (pp. 10–12), Lemma B.1.

import Mathlib
import Definitions.hex_da.hex_d6.Def_CollectiveTreeExploration_Async_LB_Traversal

namespace CollectiveTreeExploration.Async.Optimality

open scoped BigOperators
open CollectiveTreeExploration.Async

/-- CM25 Proposition 5.3: a fractional tree traversal algorithm with `(a, b)` overhead, where
`a < 1 / (w 2^(2w+2))`, yields a `(16 b + 11)`-competitive width-`w` fractional tree traversal
algorithm. -/
theorem overhead_to_competitive (w : ℕ) (hw : 1 ≤ w) (a b : ℝ) (hb : 0 ≤ b)
    (ha : a < 1 / ((w : ℝ) * 2 ^ (2 * w + 2))) (x : LB.FracAlg) (hx : LB.Feasible x)
    (hover : LB.HasOverhead a b x) :
    ∃ z : LB.FracAlg, LB.FeasibleW w z ∧ LB.Competitive w (16 * b + 11) z := by sorry

end CollectiveTreeExploration.Async.Optimality
