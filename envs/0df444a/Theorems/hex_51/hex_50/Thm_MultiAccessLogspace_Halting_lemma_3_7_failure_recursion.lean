-- Prove2me | Theorems.hex_51.hex_50.Thm_MultiAccessLogspace_Halting_lemma_3_7_failure_recursion
-- name    : MultiAccessLogspace.Halting.lemma_3_7_failure_recursion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:56:13.225611+00:00
-- url     : https://prove2.me/theorems/51506300-8876-4109-8d3f-af3b045bcbc6
-- title:
--   $\delta(b-1)+b\,\delta\sum_{i<d}b^i\le\delta\sum_{i\le d}b^i\le 2\delta b^d$
-- statement:
--   These are the two estimates in the induction of the proof of Lemma 3.7 (generating hyperrulers). Let $\delta\ge0$ be real, and let $b\ge2$ and $d\ge1$ be natural numbers. Then
--
--   $$
--   \delta\,(b-1)+b\cdot\delta\,\bigl(b^1+\cdots+b^{d-1}\bigr)\ \le\ \delta\,\bigl(b^1+\cdots+b^{d}\bigr)\ \le\ 2\,\delta\, b^{d}.
--   $$
--
--   The first inequality is the union-bound step of the induction on $d$. The second turns the inductive bound into the lemma's failure probability $2\delta\cdot b^d$.
--
--   **Formalization Note** The sums are over `Finset.Icc 1 (d - 1)` and `Finset.Icc 1 d`; the statement is over $\mathbb R$.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 3.2, proof of Lemma 3.7 (PDF p. 7): "δ·(b − 1) + b·δ·(b^1 + ··· + b^{d−1}) ≤ δ·(b^1 + ··· + b^d)" and the conclusion "except with probability 2δ·b^d"

import Mathlib

namespace MultiAccessLogspace.Halting

theorem lemma_3_7_failure_recursion (δ : ℝ) (hδ : 0 ≤ δ) (b d : ℕ) (hb : 2 ≤ b) (hd : 1 ≤ d) :
    δ * (b - 1) + b * (δ * ∑ i ∈ Finset.Icc 1 (d - 1), (b : ℝ) ^ i) ≤
        δ * ∑ i ∈ Finset.Icc 1 d, (b : ℝ) ^ i ∧
      δ * ∑ i ∈ Finset.Icc 1 d, (b : ℝ) ^ i ≤ 2 * δ * (b : ℝ) ^ d := by sorry

end MultiAccessLogspace.Halting
