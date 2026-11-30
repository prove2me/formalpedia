-- Prove2me | Theorems.hex_4d.hex_7e.Thm_IDPDilation_zero_sum_partition
-- name    : IDPDilation.zero_sum_partition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T15:13:18.689978+00:00
-- url     : https://prove2.me/theorems/4d7e36ea-d593-5deb-b587-c9403b57a867
-- title:
--   Zero-sum sequences of bounded vectors split into bounded zero-sum blocks
-- statement:
--   Let $z_1,\dots,z_k\in\mathbb Z^d$ be integer vectors with entries bounded by $B$, i.e. $\|z_i\|_\infty\le B$, whose sum is zero:
--
--   $$\sum_{i=1}^{k}z_i=0.$$
--
--   Then the index set $\{1,\dots,k\}$ can be partitioned into blocks $I_1,\dots,I_c$ such that every block is again zero-sum and of bounded size:
--
--   $$\sum_{i\in I_l}z_i=0\qquad\text{and}\qquad |I_l|\le(2dB+1)^d\qquad(l=1,\dots,c).$$
--
--   The bound depends only on $d$ and $B$, not on $k$. In Ligthart's proof of periodic convexity of value functions (Claim 17.1) this allows one to treat bounded submultisets of solutions in isolation, effectively assuming that the number of averaged solutions is bounded.
--
--   **Formalization Note** The partition is given by a map from `Fin k` to `Fin c` (blocks may be empty). The proof applies the $\ell_1$-Graver bound $(2dB+1)^d$ to the $d\times k$ matrix with columns $z_i$ and the all-ones kernel vector: conformal summands are $0/1$ vectors, i.e. indicator vectors of the blocks.
-- source:
--   K. Ligthart, Value Functions of Separable Convex Integer Programs are Periodically Convex, arXiv 2606.30330, p. 16, proof of Claim 17.1 (first step: the all-ones vector in the kernel of Z̃ = [z̃1,…,z̃k] ∈ {−B..B}^{d×k} decomposes into conformal Graver elements of ℓ1-norm at most W = O(dB)^d [Eisenbrand–Hunkenschröder–Klein], i.e. a partition into zero-sum submultisets of at most W elements); explicit W = (2dB+1)^d.

import Mathlib

namespace IDPDilation

theorem zero_sum_partition {d k : ℕ} (B : ℕ) (z : Fin k → Fin d → ℤ) (hz : ∀ i j, |z i j| ≤ (B : ℤ))
    (hsum : ∑ i, z i = 0) :
    ∃ (c : ℕ) (part : Fin k → Fin c), (∀ l, ∑ i ∈ Finset.univ.filter (fun i => part i = l), z i = 0) ∧
      ∀ l, (Finset.univ.filter (fun i => part i = l)).card ≤ (2 * d * B + 1) ^ d := by sorry

end IDPDilation
