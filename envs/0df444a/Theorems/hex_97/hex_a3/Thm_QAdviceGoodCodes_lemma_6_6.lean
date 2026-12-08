-- Prove2me | Theorems.hex_97.hex_a3.Thm_QAdviceGoodCodes_lemma_6_6
-- name    : QAdviceGoodCodes.lemma_6_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:03:49.981333+00:00
-- url     : https://prove2.me/theorems/97a37b36-4707-5f08-9314-49b7fb2b63e9
-- title:
--   Lemma 6.6 (p. 22): a query-free guesser finds ℓ valid tuples with probability ≤ (1 − 1/λ^4)^{λ^5ℓ/2}
-- statement:
--   There is $\lambda_0$ such that for every $\lambda\ge\lambda_0$, every prime $q$ with $\lambda^5<q\le2\lambda^5$, every algorithm $\mathsf{Guesser}$ which makes no oracle queries and every $\ell\le2^\lambda$,
--   $$\Pr_{H\leftarrow\mathrm{Bias}_{q,1/\lambda^4,\mathbb F_q^s}}\Big[\forall i\ne j,\ (x_i,v_i)\ne(x_j,v_j)\ \wedge\ (x_i\|0^{q-\lambda},v_i)\in R_{C_\lambda,H}:\{(x_i,v_i)\}_{i=1}^\ell\leftarrow\mathsf{Guesser}(1^\ell)\Big]\le\Big(1-\frac1{\lambda^4}\Big)^{\lambda^5\ell/2}.$$
--
--   Differences from the source:
--   - generalization: any algorithm Guesser which makes no oracle queries → any sub-probability distribution on ℓ-tuples of {0,1}^λ × Σ^q (independent of H); reason: every query-free algorithm has such an output distribution
--   - reading: q a prime with λ^5 < q ≤ 2λ^5 (the fixed code family) → every such prime q, with λ₀ independent of q; reason: the lemma needs no uniformity, and the proof's threshold (Corollary 4.18) depends only on λ
-- source:
--   arXiv:2602.09385v2, Lemma 6.6, p. 22

import Mathlib
import Definitions.hex_3a.hex_3d.Def_QAdviceGoodCodes_Oracle

set_option autoImplicit false

namespace QAdviceGoodCodes

/-- **Lemma 6.6 (Guessing probability upper bound)** (arXiv:2602.09385v2, p. 22). For sufficiently
large `λ` (and every prime `q` with `λ^5 < q ≤ 2λ^5`): for every algorithm `Guesser` which makes no
oracle queries (any distribution on `ℓ`-tuples) and every `ℓ ≤ 2^λ`,
`Pr_{H ← Bias_{q,1/λ^4,F_q^s}}[{(x_i, v_i)}_{i=1}^ℓ ← Guesser(1^ℓ) are pairwise distinct with
(x_i ‖ 0^{q−λ}, v_i) ∈ R_{C_λ,H}] ≤ (1 − 1/λ^4)^{λ^5 ℓ/2}`. -/
theorem lemma_6_6 :
    ∃ lam0 : ℕ, ∀ lam : ℕ, lam0 ≤ lam → ∀ (q : ℕ) [Fact q.Prime], lam ^ 5 < q → q ≤ 2 * lam ^ 5 →
      ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (2 : ℝ) ^ lam → ∀ D : (Fin ℓ → XQ q lam) → ℝ, IsSubDist D →
        hashExp q lam (guessSuccQ q lam D) ≤
          (1 - 1 / (lam : ℝ) ^ 4) ^ ((lam : ℝ) ^ 5 * (ℓ : ℝ) / 2) := by sorry

end QAdviceGoodCodes
