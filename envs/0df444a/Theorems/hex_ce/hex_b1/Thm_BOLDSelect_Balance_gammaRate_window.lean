-- Prove2me | Theorems.hex_ce.hex_b1.Thm_BOLDSelect_Balance_gammaRate_window
-- name    : BOLDSelect.Balance.gammaRate_window
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:02:35.448841+00:00
-- url     : https://prove2.me/theorems/ceb1ab00-9225-5b00-9582-0a3f147ceb33
-- title:
--   Window continuity of $\Gamma_{x,y}$: $|\Gamma^n-\Gamma^t|\le\varepsilon' n$ for $t\in[(1-\varepsilon)n,n]$
-- statement:
--   Let $x,y$ be two alternatives whose true means lie in the interiors of their parameter intervals, $\mu_x\in(a_x,b_x)$ and $\mu_y\in(a_y,b_y)$, and let Assumption 2 (continuity of $I$ and of $D=\partial_u I$ on the effective domain) hold. Let $x^0,x^1,\dots$ be any allocation sequence with sample sizes $N^n_z=\#\{m<n: x^m=z\}$, and let $\theta^n$ be any sequence of parameter vectors with $\theta^n_x\to\mu_x$ and $\theta^n_y\to\mu_y$. Write
--   $$
--   \Gamma^n_{x,y}=N^n_xI_x(u^n_{x,y};\theta^n_x)+N^n_yI_y(u^n_{x,y};\theta^n_y)
--   $$
--   for the quantity (11) at stage $n$, where $u^n_{x,y}$ solves (10).
--
--   Then for every $\varepsilon'>0$ there is $\varepsilon>0$ such that, for all sufficiently large $n$ and every integer $t$ with $(1-\varepsilon)n\le t\le n$,
--   $$
--   \Gamma^n_{x,y}\le\Gamma^t_{x,y}+\varepsilon' n\qquad\text{and}\qquad\Gamma^t_{x,y}\le\Gamma^n_{x,y}+\varepsilon' n .
--   $$
--
--   In words, $\Gamma_{x,y}$ cannot move by more than a small fraction of $n$ over a window of $\varepsilon n$ stages once the sample means have settled. This is the continuity step in the proof of Theorem 4: between two consecutive samples of a suboptimal alternative the quantities $\Gamma^n_{x^*,y}$ change by $o(n)$, while they grow linearly in $n$.
--
--   **Formalization Note** $\Gamma$ takes values in $[0,\infty]$ and the error is added as $\mathrm{ofReal}(\varepsilon' n)$. The sample means are an arbitrary convergent sequence, so the lemma is deterministic.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §4, proof of Theorem 4, p. 3375 (continuity of Gamma between consecutive samples; uses Assumption 2, p. 3370)

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem gammaRate_window {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (hA2 : Assumption2 Fam a b) (xs : ℕ → Fin M) (θ : ℕ → Fin M → ℝ) (x y : Fin M)
    (hμx : μ x ∈ Ioo (a x) (b x)) (hμy : μ y ∈ Ioo (a y) (b y))
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 (μ x)))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 (μ y))) :
    ∀ ε' > 0, ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (1 - ε) * (n : ℝ) ≤ t → t ≤ n →
      gammaRate Fam (sampleCount xs n) (θ n) x y ≤
          gammaRate Fam (sampleCount xs t) (θ t) x y + ENNReal.ofReal (ε' * n) ∧
        gammaRate Fam (sampleCount xs t) (θ t) x y ≤
          gammaRate Fam (sampleCount xs n) (θ n) x y + ENNReal.ofReal (ε' * n) := by sorry

end BOLDSelect.Balance
