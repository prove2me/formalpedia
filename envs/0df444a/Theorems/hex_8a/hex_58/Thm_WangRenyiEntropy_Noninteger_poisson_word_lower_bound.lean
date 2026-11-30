-- Prove2me | Theorems.hex_8a.hex_58.Thm_WangRenyiEntropy_Noninteger_poisson_word_lower_bound
-- name    : WangRenyiEntropy.Noninteger.poisson_word_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:46:03.796752+00:00
-- url     : https://prove2.me/theorems/8a58349e-4a22-5e3b-8d30-bcf86c38ccf3
-- title:
--   Theorem 3.2 in the Poissonized model, with success threshold $3/5$
-- statement:
--   The Poissonized core of Theorem 3.2.
--
--   Fix a noninteger order $\alpha>0$. There are $c_\alpha>0$, $d_0(\alpha)\ge2$ and $0<\varepsilon_0(\alpha)\le1/16$ such that the following holds for all $d\ge d_0$ and $0<\varepsilon\le\varepsilon_0$, provided that, when $\alpha>1$,
--   $$\frac{d^{1-1/\alpha}}{\varepsilon^2}\le\frac{d}{\varepsilon^{1/\alpha}\log d}.$$
--   For every expected sample size $0\le M\le c_\alpha\,\frac{d^{\max\{1/\alpha,1\}}}{\varepsilon^{1/\alpha}\log d}$ and every randomized estimator $A$ that observes a word of length $\mathrm{Poi}(M)$ with iid letters from an unknown law $p$ on $d$ symbols, there is a law $p$ with
--   $$\Pr_p\big[|A-H_\alpha(p)|\le\varepsilon\big]<\frac35 .$$
--
--   The proof is the two-prior argument of Theorem 3.2: the random laws $p(U)$ built from the moment matching pair of Lemma 3.1 have Rényi entropies concentrated near two values $8\varepsilon$ apart (Condition (1)), while their Poissonized observation laws are within total variation $0.1$ (Condition (2), via Lemma 2.3). The extra hypothesis for $\alpha>1$ is the case distinction at the start of that proof; the complementary case is covered by Lemma 1.3.
-- source:
--   Qisheng Wang, Settling the Sample Complexity of Rényi Entropy Estimation, STOC 2027 submission #447, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/447.pdf, printed pp. 9-12 (Theorem 3.2 and its proof, Conditions (1)-(2))

import Mathlib
import Definitions.hex_53.hex_56.Def_WangRenyiEntropy_Noninteger_Estimator

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WangRenyiEntropy.Noninteger

theorem poisson_word_lower_bound (α : ℝ) (hα : NonintegerOrder α) :
    ∃ c : ℝ, 0 < c ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧ ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ 1 / 16 ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
      (1 < α → rateB α d ε ≤ rateA α d ε) →
      ∀ M : ℝ, 0 ≤ M → M ≤ c * rateA α d ε →
      ∀ A : Estimator (PoissonWord d), ∃ p : Law d,
        successProbability (poissonWordLaw M p) A (entropy α p) ε < (3 / 5 : ℝ≥0∞) := by sorry

end WangRenyiEntropy.Noninteger
