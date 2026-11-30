-- Prove2me | Theorems.hex_b8.hex_33.Thm_IdentityTesting39_ExactRadius_sec10_poisson_tail
-- name    : IdentityTesting39.ExactRadius.sec10_poisson_tail
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T16:35:12.537539+00:00
-- url     : https://prove2.me/theorems/b833530a-83d0-47e1-a2b1-547d66b414bc
-- title:
--   Poisson count underflow: $\Pr(\operatorname{Poi}(n)\ge M)\ge 1-e^{M-n/2}$
-- statement:
--   For every real $n\ge 0$ and every natural number $M$,
--
--   $$\Pr\bigl(\operatorname{Poi}(n)\ge M\bigr)\ \ge\ 1-e^{\,M-n/2}.$$
--
--   In particular, when the sample budget satisfies $M\le n/4$, a Poisson($n$) count falls below $M$ with probability at most $e^{-n/4}$. This quantifies the count underflow that is absorbed when a fixed-sample test is simulated inside the Poisson experiment.
--
--   **Formalization Note** The Poisson law is Mathlib's `poissonMeasure` with rate `Real.toNNReal n`.
-- source:
--   Zhijie Zheng, An Exact-Radius Convex Characterization of Discrete Identity Testing, STOC 2027 submission #39, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/39.pdf, §10 (printed p.13) and Appendix C.5 (printed p.21): 'The probability of a Poisson count below the required sample budget is exponentially small above a fixed numerical budget'

import Mathlib

open MeasureTheory ProbabilityTheory

namespace IdentityTesting39.ExactRadius

/-- §10 and Appendix C.5, printed pp.13 and 21 / PDF pp.14 and 22: Poisson count underflow. -/
theorem sec10_poisson_tail (n : ℝ) (hn : 0 ≤ n) (M : ℕ) :
    1 - Real.exp ((M : ℝ) - n/2) ≤
      (poissonMeasure (Real.toNNReal n) {k | M ≤ k}).toReal := by sorry

end IdentityTesting39.ExactRadius
