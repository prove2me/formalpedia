-- Prove2me | Theorems.hex_6f.hex_ed.Thm_ColorfulSteinitz_colorful_steinitz_sup
-- name    : ColorfulSteinitz.colorful_steinitz_sup
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T14:49:13.391353+00:00
-- url     : https://prove2.me/theorems/6fed700f-8c65-44db-a45b-a6d5c429a7e2
-- title:
--   Colourful Steinitz lemma (sup norm, constant $4d+1$)
-- statement:
--   Let $d,k,n\ge 0$ and let $A=(a^j_i)$ be a $k\times n$ matrix whose entries are vectors $a^j_i\in\mathbb R^d$, equipped with the sup norm $\|\cdot\|_\infty$. Suppose $\|a^j_i\|_\infty\le L$ for all $i,j$ (with $L\ge 0$) and that all entries sum to zero:
--
--   $$\sum_{j=1}^{k}\sum_{i=1}^{n} a^j_i = 0.$$
--
--   Then the entries of each row can be permuted separately, by permutations $\pi_1,\dots,\pi_k$ of $\{1,\dots,n\}$, so that every column-prefix sum of the rearranged matrix is small: for every $m\in\{0,\dots,n\}$,
--
--   $$\Big\|\sum_{j=1}^{k}\sum_{i=1}^{m} a^j_{\pi_j(i)}\Big\|_\infty\le (4d+1)\,L.$$
--
--   The bound does not depend on $k$ or $n$. The case $k=1$ is the classical Steinitz lemma. The colourful version is the key tool for proximity and augmentation results for block-structured integer programs (n-fold, 4-block), where the rows are the blocks of a solution.
--
--   **Formalization Note** Rows are indexed by `Fin k` and columns by `Fin n` (0-based), and the prefix of length $m$ is the set of columns $i$ with $i<m$. The norm on `Fin d → ℝ` is Mathlib's sup norm.
-- source:
--   I. Bárány, A matrix version of the Steinitz lemma, arXiv:2308.10102v2, Theorem 1.3 (p. 2) via Theorem 2.1 and Theorem 2.2; colourful Steinitz lemma of Oertel–Paat–Weismantel. This is a slightly weaker constant ($4d+1$ instead of $4d-2$) for the sup norm, as used in Ligthart (arXiv 2606.30330), Cor. 12.

import Mathlib

namespace ColorfulSteinitz

theorem colorful_steinitz_sup (d k n : ℕ) (a : Fin k → Fin n → (Fin d → ℝ)) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ j i, ‖a j i‖ ≤ L) (hsum : ∑ j, ∑ i, a j i = 0) :
    ∃ π : Fin k → Equiv.Perm (Fin n), ∀ m : ℕ, m ≤ n →
      ‖∑ j, ∑ i ∈ Finset.univ.filter (fun i : Fin n => (i : ℕ) < m), a j (π j i)‖ ≤
        (4 * d + 1 : ℝ) * L := by sorry

end ColorfulSteinitz
