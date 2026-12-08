-- Prove2me | Theorems.hex_db.hex_2d.Thm_BOLDSelect_Balance_gammaRate_window_poisson
-- name    : BOLDSelect.Balance.gammaRate_window_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:31:54.346342+00:00
-- url     : https://prove2.me/theorems/db2d74b9-38db-5cc3-9b31-03a553eb6ce2
-- title:
--   Poisson: the BOLD rate (11) moves by $o(n)$ over windows of length $\varepsilon n$
-- statement:
--   For Poisson outputs, the BOLD rate $\Gamma^n_{x,y}$ of (11) changes by at most a small fraction of $n$ over a window of $\varepsilon n$ stages, once the sample means have settled.
--
--   Let every alternative have Poisson outputs, so that $I(u;\theta)=u\log(u/\theta)-u+\theta$ for $u,\theta>0$. Fix two alternatives $x,y$ with true means $\mu_x,\mu_y>0$. Let $x^0,x^1,\dots$ be any allocation sequence with sample sizes $N^n_z=\#\{m<n:\ x^m=z\}$, and let $\theta^n$ be any sequence of parameter vectors with $\theta^n_x\to\mu_x$ and $\theta^n_y\to\mu_y$. Write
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
--   This is the continuity step in the proof of Theorem 4 (p. 3375). Between two consecutive samples of an alternative, the quantities $\Gamma^n_{x^*,y}$ change by $o(n)$, while they grow linearly in $n$. It is the Poisson case of the platform's general result `gammaRate_window`, which needs a parameter-space hypothesis that Poisson outputs do not satisfy. No separation $\mu_x\neq\mu_y$ is needed.
--
--   **Formalization Note** $\Gamma$ takes values in $[0,\infty]$, and the error is added as $\mathrm{ofReal}(\varepsilon' n)$. The sample means are an arbitrary convergent sequence, so the lemma is deterministic. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$, pushed forward to $\mathbb R$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4, proof of Theorem 4, p. 3375 (continuity of Gamma between consecutive samples); Section 3, p. 3371, eq. (11); Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_window_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (xs : ℕ → Fin M) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx) (hμy : 0 < μy)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    ∀ ε' > 0, ∃ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℕ, (1 - ε) * (n : ℝ) ≤ t → t ≤ n →
      gammaRate Fam (sampleCount xs n) (θ n) x y ≤
          gammaRate Fam (sampleCount xs t) (θ t) x y + ENNReal.ofReal (ε' * n) ∧
        gammaRate Fam (sampleCount xs t) (θ t) x y ≤
          gammaRate Fam (sampleCount xs n) (θ n) x y + ENNReal.ofReal (ε' * n) := by sorry

end BOLDSelect.Balance
