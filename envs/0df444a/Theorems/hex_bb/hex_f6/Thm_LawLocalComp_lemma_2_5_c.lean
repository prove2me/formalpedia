-- Prove2me | Theorems.hex_bb.hex_f6.Thm_LawLocalComp_lemma_2_5_c
-- name    : LawLocalComp.lemma_2_5_c
-- status  : Proved
-- author  : @もち
-- created : 2026-12-12T18:03:29.914871+00:00
-- url     : https://prove2.me/theorems/bbf6d26e-194a-5901-97cf-70b99866fc5e
-- title:
--   Polylogarithmic targets need many affine pieces
-- statement:
--   Fix $s,c,C>0$. There is $c'>0$ such that for every integer $M\ge1$ and every $H:\mathbb R\to\mathbb R$ with $c(\log_2 k)^s\le H(k)\le C(\log_2 k)^s$ for all integers $1\le k\le M$, any family of $p$ closed intervals covering $[1,M]$ on each of which $H$ is affine satisfies $p\ge c'\log\log(M+2)$.
-- source:
--   Mahboub–Rahgoshay, Optimal Law-Local Compression for Stochastic Loads, STOC 2027 submission, Lemma 2.5(c), p.5

import Mathlib

namespace LawLocalComp
theorem lemma_2_5_c (s c C : ℝ) (hs : 0 < s) (hc : 0 < c) (hC : 0 < C) : ∃ c' : ℝ, 0 < c' ∧
      ∀ M : ℕ, 1 ≤ M → ∀ (H : ℝ → ℝ) (p : ℕ) (I : Fin p → ℝ × ℝ),
        Set.Icc (1 : ℝ) M ⊆ ⋃ i, Set.Icc (I i).1 (I i).2 →
        (∀ i, ∃ α₀ α₁ : ℝ, ∀ x ∈ Set.Icc (I i).1 (I i).2, H x = α₀ + α₁ * x) →
        (∀ k : ℕ, 1 ≤ k → k ≤ M →
          c * Real.logb 2 k ^ s ≤ H k ∧ H k ≤ C * Real.logb 2 k ^ s) →
        c' * Real.log (Real.log (M + 2)) ≤ p := by sorry
end LawLocalComp
