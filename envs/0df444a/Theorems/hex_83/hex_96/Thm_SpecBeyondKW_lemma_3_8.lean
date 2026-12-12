-- Prove2me | Theorems.hex_83.hex_96.Thm_SpecBeyondKW_lemma_3_8
-- name    : SpecBeyondKW.lemma_3_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:26:43.138813+00:00
-- url     : https://prove2.me/theorems/8396d6f8-a2de-5545-b12d-0e71a66de34d
-- title:
--   Lemma 3.8 — raw binomial moments E[xᵏ] ≤ 2ᵏ(kᵏ + nᵏpᵏ)
-- statement:
--   Let $x\sim\mathrm{Binom}(n,p)$. Then $\mathbb E[x^k]\le2^k(k^k+n^kp^k)$.
--
--   Differences from the source:
--   - encoding: x ∼ Binom(n, p) and E[·] → explicit sum over x = 0..n with weights binom(n,x) pˣ(1−p)^{n−x}, 0 ≤ p ≤ 1; reason: the expectation of the binomial distribution written out
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 3.8, p. 19 (PDF 19)

import Mathlib

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

/-- **Lemma 3.8**, arXiv:2607.27117v1, p. 19. If `x ∼ Binom(n, p)` then `E[xᵏ] ≤ 2ᵏ (kᵏ + nᵏ pᵏ)` (with `0⁰ = 1`). -/
theorem lemma_3_8 (n k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ x ∈ Finset.range (n + 1), (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) * (x : ℝ) ^ k ≤
      2 ^ k * ((k : ℝ) ^ k + (n : ℝ) ^ k * p ^ k) := by sorry

end SpecBeyondKW
