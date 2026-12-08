-- Prove2me | Theorems.hex_a6.hex_6a.Thm_BOLDSelect_Balance_pics_limsup_le_inconsistency_probability
-- name    : BOLDSelect.Balance.pics_limsup_le_inconsistency_probability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T21:26:33.102359+00:00
-- url     : https://prove2.me/theorems/a66a55e9-f561-5c71-ae81-c71fbfeb3e5e
-- title:
--   Limsup of the probability of incorrect selection is at most the probability that consistency fails
-- statement:
--   For any run of the BOLD sampling rule, the asymptotic probability of incorrect selection is bounded by the probability that consistency fails.
--
--   Let there be $M$ alternatives with true means $\mu_x$ and a unique best alternative $x^*$, so that $\mu_x<\mu_{x^*}$ for all $x\ne x^*$. Let $W^k_x$ be the $k$-th observation of alternative $x$, and assume the strong law of large numbers holds almost surely for every $x$:
--
--   $$
--   \frac1k\sum_{j<k}W^j_x\to\mu_x .
--   $$
--
--   Let $x^0,x^1,\dots$ be measurable sampling decisions with counts $N^n_x$, and let $\theta^n$ be the resulting sample means. Then
--
--   $$
--   \limsup_{n\to\infty}\ \mathbb P\big(x^*\notin\arg\max_x\theta^n_x\big)\ \le\ \mathbb P\big(\exists x:\ N^n_x\not\to\infty\big).
--   $$
--
--   The probability of incorrect selection (p. 3369) can therefore stay bounded away from zero only if consistency (Theorem 1, p. 3374) fails with positive probability. In particular, a consistent procedure has vanishing probability of incorrect selection.
--
--   **Formalization Note** The underlying measure is any finite measure, and probabilities take values in $[0,\infty]$. The observations and decisions are measurable. Nothing is assumed about how the decisions are chosen.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2: probability of incorrect selection P(x^{*,n} != x^*), p. 3369; Section 4: Theorem 1 (consistency), p. 3374

import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem pics_limsup_le_inconsistency_probability {M : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (W : Fin M → ℕ → Ω → ℝ) (hWm : ∀ x k, Measurable (W x k))
    (X : ℕ → Ω → Fin M) (hXm : ∀ n, Measurable (X n)) (θ0 : Fin M → ℝ)
    (μ : Fin M → ℝ) (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (hlln : ∀ᵐ ω ∂P, ∀ x : Fin M,
      Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, W x j ω) / (k : ℝ)) atTop (𝓝 (μ x))) :
    limsup (fun n => P {ω | xstar ∉
      argmaxSet (sampleMean θ0 (fun x k => W x k ω) (fun m => X m ω) n)}) atTop ≤
      P {ω | ¬ ∀ x : Fin M, Tendsto (fun n => sampleCount (fun m => X m ω) n x) atTop atTop} := by sorry

end BOLDSelect.Balance
