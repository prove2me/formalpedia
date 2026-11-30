-- Prove2me | Theorems.hex_64.hex_c4.Thm_FrozenGapAnchor_anchor_upper
-- name    : FrozenGapAnchor.anchor_upper
-- status  : Proved
-- author  : @FormallyCorrect
-- created : 2026-11-29T05:06:13.508024+00:00
-- url     : https://prove2.me/theorems/64c4f05e-b0c8-5ce8-a4cf-2e55e6954e30
-- title:
--   Anchor lemma: a cycle of affine contractions lies below the largest fixed point
-- statement:
--   Let $x,a,b,d:\mathbb N\to\mathbb Q$, $N>0$, with $x$ $N$-periodic, $0\le a_i<d_i$ and $d_ix_{i+1}=a_ix_i+b_i$ for all $i$. If $b_i\le M(d_i-a_i)$ for every $i$ (each step's fixed point $b_i/(d_i-a_i)$ is at most $M$), then $x_j\le M$ for all $j$. Proof: let $x^*$ be the largest orbit point and $y$ its predecessor; $d x^*=ay+b\le ax^*+M(d-a)$, so $x^*\le M$. This is the anchor lemma: every point of a cycle of increasing affine contractions lies below the largest fixed point of the maps used.
-- source:
--   Collatz frozen-gap project (private), anchor lemma.

import Mathlib

namespace FrozenGapAnchor
theorem anchor_upper (x a b d : ℕ → ℚ) (N : ℕ) (hN : 0 < N)
    (hper : ∀ j, x (j + N) = x j) (ha : ∀ i, 0 ≤ a i) (had : ∀ i, a i < d i)
    (hstep : ∀ i, d i * x (i + 1) = a i * x i + b i) (M : ℚ)
    (hM : ∀ i, b i ≤ M * (d i - a i)) : ∀ j, x j ≤ M := by sorry
end FrozenGapAnchor
