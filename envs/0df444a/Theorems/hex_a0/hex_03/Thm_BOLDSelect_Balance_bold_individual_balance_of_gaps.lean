-- Prove2me | Theorems.hex_a0.hex_03.Thm_BOLDSelect_Balance_bold_individual_balance_of_gaps
-- name    : BOLDSelect.Balance.bold_individual_balance_of_gaps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:09:51.213749+00:00
-- url     : https://prove2.me/theorems/a003a623-1efb-5c80-82e6-2200c2060fb3
-- title:
--   Theorem 4 along a consistent run with sublinear sampling gaps: $\Gamma^n_{x^*,y}/\Gamma^n_{x^*,z}\to1$
-- statement:
--   Fix one sample path and let $x^*$ be the alternative with the strictly largest true mean. Assume:
--
--   1. the observations of every alternative satisfy the strong law, $\frac1k\sum_{j<k}W^{j}_x\to\mu_x$, and lie in the parameter spaces $\Theta_x$;
--   2. $x^0,x^1,\dots$ is a run of BOLD (Figure 1) that is consistent, i.e. $N^n_x\to\infty$ for every $x$;
--   3. every suboptimal alternative is sampled within every final stretch of length proportional to $n$: for every $z\ne x^*$ and every $\varepsilon>0$, for all large $n$ there is a stage $t$ with $(1-\varepsilon)n\le t\le n$ and $x^t=z$.
--
--   Under Assumptions 1–3 (no probabilistic structure is involved), for any $y,z\ne x^*$,
--   $$
--   \lim_{n\to\infty}\frac{\Gamma^n_{x^*,y}}{\Gamma^n_{x^*,z}}=1 .
--   $$
--
--   This is the deterministic core of Theorem 4 (the individual balance conditions (6) hold asymptotically). The third hypothesis says that the gaps between consecutive samples of a suboptimal alternative are $o(n)$. The paper establishes it through $O(\sqrt{n\log\log n})$ bounds on these gaps.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, Theorem 4 and the discussion of its proof, p. 3375

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace BOLDSelect.Balance

theorem bold_individual_balance_of_gaps
    {M : ℕ} (hM : 2 < M)
    (Fam : Fin M → ℝ → Measure ℝ) (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ))
    (μ : Fin M → ℝ) (hμ : Function.Injective μ)
    (xstar : Fin M) (hxstar : ∀ x, x ≠ xstar → μ x < μ xstar)
    (a b : Fin M → ℝ) (hH : ∀ x, a x < b x ∧ μ x ∈ Set.Ioo (a x) (b x))
    (Θ : Fin M → Set ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA1 : Assumption1 Fam a b) (hA2 : Assumption2 Fam a b) (hA3 : Assumption3 Fam)
    (w : Fin M → ℕ → ℝ) (hwΘ : ∀ x k, w x k ∈ Θ x)
    (hLLN : ∀ x, Tendsto (fun k : ℕ => (∑ j ∈ Finset.range k, w x j) / (k : ℝ)) atTop
      (𝓝 (μ x)))
    (θ0 : Fin M → ℝ) (hθ0 : ∀ x, θ0 x ∈ Θ x) (xs : ℕ → Fin M)
    (hxs : IsBOLD Fam θ0 w xs)
    (hcons : ∀ x : Fin M, Tendsto (fun n => sampleCount xs n x) atTop atTop)
    (hgap : ∀ z : Fin M, z ≠ xstar → ∀ ε > 0, ∀ᶠ n : ℕ in atTop,
      ∃ t : ℕ, (1 - ε) * (n : ℝ) ≤ t ∧ t ≤ n ∧ xs t = z) :
    ∀ y z : Fin M, y ≠ xstar → z ≠ xstar →
      Tendsto (fun n => gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar y /
        gammaRate Fam (sampleCount xs n) (sampleMean θ0 w xs n) xstar z) atTop (𝓝 1) := by sorry

end BOLDSelect.Balance
