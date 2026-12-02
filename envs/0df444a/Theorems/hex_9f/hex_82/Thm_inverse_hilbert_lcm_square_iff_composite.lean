-- Prove2me | Theorems.hex_9f.hex_82.Thm_inverse_hilbert_lcm_square_iff_composite
-- name    : inverse_hilbert_lcm_square_iff_composite
-- status  : Proved
-- author  : @bueno_ricardo
-- created : 2026-12-02T01:10:34.915898+00:00
-- url     : https://prove2.me/theorems/9f824076-64d7-57c8-bbab-a47bf3a690fb
-- title:
--   When is the LCM of the inverse Hilbert matrix entries a square?
-- statement:
--   Let $n\ge2$, let $H_n$ be the Hilbert matrix, and let $M_n$ be the least common multiple of the absolute entries of $H_n^{-1}$ (OEIS A111237). Put $P=2n-1$ and $L_n=\operatorname{lcm}_{0\le i<n}\bigl(n\binom{n-1}{i}\binom{n+i}{i}\bigr)$. Then
--   $$
--   M_n=\begin{cases}L_n^2/P,& P\text{ prime},\\L_n^2,&P\text{ composite}.\end{cases}
--   $$
--   In particular, $M_n$ is a perfect square if and only if $2n-1$ is composite. The formal statement defines the absolute matrix entries by their classical binomial formula.
-- source:
--   Roger Hui, OEIS A111237 (2005), https://oeis.org/A111237. Square-term question motivated by Ricardo Marangoni Brandão Bueno's Hilbert notebook, Desenvolvimento RH. Classical inverse-entry formula: N. J. Higham, https://nhigham.com/2020/06/30/what-is-the-hilbert-matrix/.

import Mathlib

theorem inverse_hilbert_lcm_square_iff_composite (n : ℕ) (hn : 2 ≤ n) :
    let r := n-1
    let s := Finset.range n
    let A (i : ℕ) := n * r.choose i * (n+i).choose i
    let E (ij : ℕ × ℕ) := (ij.1+ij.2+1) * (n+ij.1).choose (r-ij.2) *
      (n+ij.2).choose (r-ij.1) * ((ij.1+ij.2).choose ij.1)^2
    let L := s.lcm A
    let M := (s ×ˢ s).lcm E
    M * (if (2*n-1).Prime then 2*n-1 else 1) = L^2 ∧
      (IsSquare M ↔ ¬(2*n-1).Prime) := by sorry
