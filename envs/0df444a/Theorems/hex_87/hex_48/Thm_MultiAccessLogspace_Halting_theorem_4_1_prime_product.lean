-- Prove2me | Theorems.hex_87.hex_48.Thm_MultiAccessLogspace_Halting_theorem_4_1_prime_product
-- name    : MultiAccessLogspace.Halting.theorem_4_1_prime_product
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T15:48:41.450131+00:00
-- url     : https://prove2.me/theorems/8748cd68-1edb-4721-bde0-0c60ed220176
-- title:
--   $\prod_{i\le 8n}p_i\ge\prod_{i=4n+1}^{8n}p_i>(4n)^{4n}$
-- statement:
--   This is the product estimate behind the Chinese-remainder representation in the proof of Theorem 4.1.
--
--   Let $p_1<p_2<\cdots$ be the primes in increasing order and let $n\ge1$. Then
--
--   $$
--   \prod_{i=1}^{8n}p_i\ \ge\ \prod_{i=4n+1}^{8n}p_i\ >\ (4n)^{4n}.
--   $$
--
--   In the source, $N\le(4n)^{4n}$ by Lemma 3.5. The estimate therefore shows that the residues of $N$ (and of $S\le N$) modulo $p_1,\dots,p_{8n}$ determine $N$ and $S$ uniquely, by the Chinese Remainder Theorem. This lets the log-space algorithm count with $O(\log n)$-bit residues.
--
--   **Formalization Note** `Nat.nth Nat.Prime i` is the $(i+1)$-st prime ($0$-indexed), so the source's range $i=4n+1,\dots,8n$ becomes `Finset.Ico (4n) (8n)` and $i=1,\dots,8n$ becomes `Finset.range (8n)`.
-- source:
--   Hoza, Multi-Access Randomness Saves Space, Even for Halting Algorithms (STOC 2027 submission #92), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/92.pdf, Section 4, proof of Theorem 4.1, 'Efficiency' (PDF p. 9): "∏_{i=1}^{8n} p_i ≥ ∏_{i=4n+1}^{8n} p_i > (4n)^{4n} ≥ N"

import Mathlib

namespace MultiAccessLogspace.Halting

theorem theorem_4_1_prime_product (n : ℕ) (hn : 1 ≤ n) :
    (4 * n) ^ (4 * n) < ∏ i ∈ Finset.Ico (4 * n) (8 * n), Nat.nth Nat.Prime i ∧
    ∏ i ∈ Finset.Ico (4 * n) (8 * n), Nat.nth Nat.Prime i ≤
      ∏ i ∈ Finset.range (8 * n), Nat.nth Nat.Prime i := by sorry

end MultiAccessLogspace.Halting
