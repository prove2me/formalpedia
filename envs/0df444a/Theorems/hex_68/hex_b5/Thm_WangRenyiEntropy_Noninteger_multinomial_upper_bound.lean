-- Prove2me | Theorems.hex_68.hex_b5.Thm_WangRenyiEntropy_Noninteger_multinomial_upper_bound
-- name    : WangRenyiEntropy.Noninteger.multinomial_upper_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:46:02.182177+00:00
-- url     : https://prove2.me/theorems/68b54a69-3f0e-5ee8-a362-d30e265d4b0d
-- title:
--   Upper half of Theorem 1.1: a multinomial estimator with $O_\alpha(A_\alpha+B_\alpha)$ samples
-- statement:
--   Upper half of Theorem 1.1, in the multinomial sampling model.
--
--   Fix a noninteger order $\alpha>0$. Write
--   $$A_\alpha(d,\varepsilon)=\frac{d^{\max\{1/\alpha,1\}}}{\varepsilon^{1/\alpha}\log d},\qquad B_\alpha(d,\varepsilon)=\frac{d^{|1-1/\alpha|}}{\varepsilon^{2}}.$$
--   There are a constant $C_\alpha>0$ and a threshold $d_0(\alpha)\ge 2$ such that for every alphabet size $d\ge d_0$ and every accuracy $0<\varepsilon\le 1$ there is a sample size $n\le C_\alpha\,(A_\alpha(d,\varepsilon)+B_\alpha(d,\varepsilon))$ and a single randomized estimator $\widehat H$, chosen before the unknown law, which observes an iid word of length $n$ from any law $p$ on $d$ symbols and satisfies
--   $$\Pr_p\big[|\widehat H-H_\alpha(p)|\le\varepsilon\big]\ge\frac23\quad\text{for every law }p.$$
--
--   This is the sufficiency direction of the main theorem; it combines the Poissonized estimator of Theorem 4.1 (Eq. (20)) with a simulation of Poisson batch sizes inside a fixed multinomial sample.
-- source:
--   Qisheng Wang, Settling the Sample Complexity of Rényi Entropy Estimation, STOC 2027 submission #447, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/447.pdf, printed pp. 2 and 12-17 (Theorem 1.1 upper bound, Theorem 4.1 and Fact 1.2)

import Mathlib
import Definitions.hex_53.hex_56.Def_WangRenyiEntropy_Noninteger_Estimator

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WangRenyiEntropy.Noninteger

theorem multinomial_upper_bound (α : ℝ) (hα : NonintegerOrder α) :
    ∃ C : ℝ, 0 < C ∧ ∃ d₀ : ℕ, 2 ≤ d₀ ∧
      ∀ d : ℕ, d₀ ≤ d → ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ n : ℕ, (n : ℝ) ≤ C * (rateA α d ε + rateB α d ε) ∧
        MultinomialAchievable α ε d n := by sorry

end WangRenyiEntropy.Noninteger
