-- Prove2me | Theorems.hex_6f.hex_8f.Thm_SpecBeyondKW_lemma_3_7
-- name    : SpecBeyondKW.lemma_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:26:45.271803+00:00
-- url     : https://prove2.me/theorems/6f8f64cb-5079-522e-96b7-a983c55a4194
-- title:
--   Lemma 3.7 — falling-factorial moments of the binomial
-- statement:
--   Let $x\sim\mathrm{Binom}(n,p)$. Then $\mathbb E[x^{\downarrow k}]=n^{\downarrow k}p^k$.
--
--   Differences from the source:
--   - encoding: x ∼ Binom(n, p) and E[·] → explicit sum over x = 0..n with weights binom(n,x) pˣ(1−p)^{n−x}, 0 ≤ p ≤ 1; reason: the expectation of the binomial distribution written out
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Lemma 3.7, p. 19 (PDF 19)

import Mathlib

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

/-- **Lemma 3.7**, arXiv:2607.27117v1, p. 19. If `x ∼ Binom(n, p)` then `E[x^{↓k}] = n^{↓k} p^k`. The expectation
is written out over the binomial probabilities `binom(n, x) pˣ (1 − p)^{n−x}`, `x = 0, …, n`;
`x^{↓k} = x(x−1)⋯(x−k+1)` is `Nat.descFactorial x k`. -/
theorem lemma_3_7 (n k : ℕ) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∑ x ∈ Finset.range (n + 1),
        (n.choose x : ℝ) * p ^ x * (1 - p) ^ (n - x) * (x.descFactorial k : ℝ) =
      (n.descFactorial k : ℝ) * p ^ k := by sorry

end SpecBeyondKW
