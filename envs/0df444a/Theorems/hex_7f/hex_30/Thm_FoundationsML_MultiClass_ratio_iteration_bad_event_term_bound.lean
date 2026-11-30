-- Prove2me | Theorems.hex_7f.hex_30.Thm_FoundationsML_MultiClass_ratio_iteration_bad_event_term_bound
-- name    : FoundationsML.MultiClass.ratio_iteration_bad_event_term_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T13:32:49.997947+00:00
-- url     : https://prove2.me/theorems/7f300092-b729-50d4-9d33-71ee313ddf33
-- title:
--   $4N e^{-n\varepsilon/2}\le\varepsilon$ for $\varepsilon\ge2\log n/n$, $N\le\log_2\log_2\varepsilon^{-1}$ and all large $n$
-- statement:
--   This is an elementary estimate used in the inductive proof of Lemma 1 in Koltchinskii and Panchenko's Section 3. It controls the probability of the exceptional events $E_N^c$ by $\varepsilon$.
--
--   There is $n_0$ such that for every $n\ge n_0$, every $\varepsilon<1$ with
--   $$
--   \varepsilon\ge\frac{2\log n}{n},
--   $$
--   and every integer $N\ge0$ with $N\le\log_2\log_2\varepsilon^{-1}$,
--   $$
--   4N\,e^{-n\varepsilon/2}\le\varepsilon .
--   $$
--
--   In the paper, the lower bound on $\varepsilon$ is the part $\varepsilon\ge2\log n/n$ of condition (3.2). The bound on $N$ is condition (3.3) on the number of iterations of the ratio recursion. The estimate turns $\mathbb E\|P_n-P\|_{\mathcal G_N}\le c\sqrt{r_N\varepsilon}+4Ne^{-n\varepsilon/2}$ into $\mathbb E\|P_n-P\|_{\mathcal G_N}\le c'\sqrt{r_N\varepsilon}$.
--
--   **Formalization Note** Logarithms are natural, $\log_2$ is `Real.logb 2`, and the existence of $n_0$ makes "for all large enough $n$" explicit. The proof takes $n_0=\lceil e^{64}\rceil$.
-- source:
--   Koltchinskii and Panchenko, Empirical margin distributions and bounding the generalization error of combined classifiers, Ann. Statist. 30(1) (2002); arXiv:math/0405343, https://arxiv.org/abs/math/0405343, Section 3, proof of Lemma 1, p. 14: 'Since 4N e^{-n eps/2} <= eps (it holds due to the conditions (3.2) and (3.3), for all large enough n)', with (3.2): eps >= 2 log n / n and (3.3): N <= log_2 log_2 eps^{-1}

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Complex.ExponentialBounds

namespace FoundationsML.MultiClass

theorem ratio_iteration_bad_event_term_bound : ∃ n0 : ℕ, ∀ n : ℕ, n0 ≤ n → ∀ ε : ℝ, 2 * Real.log n / n ≤ ε → ε < 1 →
    ∀ N : ℕ, (N : ℝ) ≤ Real.logb 2 (Real.logb 2 (1 / ε)) →
      4 * N * Real.exp (-(n * ε / 2)) ≤ ε := by sorry

end FoundationsML.MultiClass
