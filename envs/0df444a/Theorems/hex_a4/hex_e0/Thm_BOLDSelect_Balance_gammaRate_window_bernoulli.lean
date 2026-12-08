-- Prove2me | Theorems.hex_a4.hex_e0.Thm_BOLDSelect_Balance_gammaRate_window_bernoulli
-- name    : BOLDSelect.Balance.gammaRate_window_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:36:41.610486+00:00
-- url     : https://prove2.me/theorems/a4e0de5f-1577-5a4e-ae32-199fb9ae9126
-- title:
--   Bernoulli: the BOLD rate (11) moves by $o(n)$ over windows of length $\varepsilon n$
-- statement:
--   For Bernoulli outputs, the BOLD rate $\Gamma^n_{x,y}$ of (11) changes by at most a small fraction of $n$ over a window of $\varepsilon n$ stages, once the sample means have settled.
--
--   Let every alternative have Bernoulli outputs, so that $I(u;\theta)=K(u,\theta)=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta}$ is the Bernoulli Kullback–Leibler divergence. Fix two alternatives $x,y$ with true success probabilities $\mu_x,\mu_y\in(0,1)$. Let $x^0,x^1,\dots$ be any allocation sequence with sample sizes $N^n_z=\#\{m<n:\ x^m=z\}$, and let $\theta^n$ be any sequence of parameter vectors with $\theta^n_x\to\mu_x$ and $\theta^n_y\to\mu_y$. Write
--
--   $$
--   \Gamma^n_{x,y}=N^n_xI_x(u^n_{x,y};\theta^n_x)+N^n_yI_y(u^n_{x,y};\theta^n_y)
--   $$
--
--   for the quantity (11) at stage $n$, where $u^n_{x,y}$ solves (10).
--
--   Then for every $\varepsilon'>0$ there is $\varepsilon>0$ such that, for all sufficiently large $n$ and every integer $t$ with $(1-\varepsilon)n\le t\le n$,
--
--   $$
--   \Gamma^n_{x,y}\le\Gamma^t_{x,y}+\varepsilon' n\qquad\text{and}\qquad\Gamma^t_{x,y}\le\Gamma^n_{x,y}+\varepsilon' n .
--   $$
--
--   This is the continuity step in the proof of Theorem 4 (p. 3375). Between two consecutive samples of an alternative, the quantities $\Gamma^n_{x^*,y}$ change by $o(n)$, while they grow linearly in $n$. It is the Bernoulli case of the platform's general result `gammaRate_window`, which needs a parameter-space hypothesis that Bernoulli outputs do not satisfy. No separation $\mu_x\neq\mu_y$ is needed.
--
--   **Formalization Note** $\Gamma$ takes values in $[0,\infty]$, and the error is added as $\mathrm{ofReal}(\varepsilon' n)$. The sample means are an arbitrary convergent sequence, so the lemma is deterministic. The family is the two-point law $(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4, proof of Theorem 4, p. 3375 (continuity of Gamma between consecutive samples); Section 3, p. 3371, eq. (11); Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_window_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (xs : ℕ → Fin M) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx ∧ μx < 1) (hμy : 0 < μy ∧ μy < 1)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    ∀ ε' > 0, ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (1 - ε) * (n : ℝ) ≤ t → t ≤ n →
      gammaRate Fam (sampleCount xs n) (θ n) x y ≤
          gammaRate Fam (sampleCount xs t) (θ t) x y + ENNReal.ofReal (ε' * n) ∧
        gammaRate Fam (sampleCount xs t) (θ t) x y ≤
          gammaRate Fam (sampleCount xs n) (θ n) x y + ENNReal.ofReal (ε' * n) := by sorry

end BOLDSelect.Balance
