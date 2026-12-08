-- Prove2me | Theorems.hex_6b.hex_15.Thm_BOLDSelect_Balance_gammaRate_le_mul_count_bernoulli
-- name    : BOLDSelect.Balance.gammaRate_le_mul_count_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:15:02.864533+00:00
-- url     : https://prove2.me/theorems/6b15c66f-3c23-5458-8fc2-6299deb173ed
-- title:
--   Bernoulli: the BOLD rate (11) is at most a constant times $N_y$
-- statement:
--   For Bernoulli outputs, the BOLD rate $\Gamma^n_{x,y}$ grows at most linearly in the sample count of $y$.
--
--   Let every alternative have Bernoulli outputs. Consider two alternatives $x,y$ along a sequence of times $n$, with arbitrary sample counts $N^n_x,N^n_y$, and sample means $\theta^n_x\to\mu_x\in(0,1)$ and $\theta^n_y\to\mu_y\in(0,1)$. Then there is a constant $C\ge0$ such that, for all large $n$,
--   $$\Gamma^n_{x,y}=N^n_xI_x(u^n_{x,y};\theta^n_x)+N^n_yI_y(u^n_{x,y};\theta^n_y)\le C\,N^n_y .$$
--
--   This is the upper half of the comparison $\Gamma^n_{x,y}\asymp\min\{N^n_x,N^n_y\}$, which is used in the proof of Theorem 2 (p. 3374): BOLD assigns $O(n)$ samples to every alternative. It is the Bernoulli case of the platform's general result `gammaRate_le_mul_count`, which needs a parameter-space hypothesis that Bernoulli outputs do not satisfy. No separation $\mu_x\ne\mu_y$ is needed.
--
--   **Formalization Note** $\Gamma^n_{x,y}$ is `gammaRate Fam (N n) (θ n) x y` in $[0,\infty]$, and the bound reads `(N n y : ℝ≥0∞) * ENNReal.ofReal C`. The family is $\theta\mapsto(1-\bar\theta)\delta_0+\bar\theta\delta_1$ with $\bar\theta$ the clamp of $\theta$ to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, p. 3372, eq. (11); Section 4, p. 3374, Theorem 2 (BOLD assigns O(n) samples to every alternative; upper half of Gamma^n_(x,y) ~ min(N^n_x, N^n_y)); Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem gammaRate_le_mul_count_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx ∧ μx < 1)
    (hμy : 0 < μy ∧ μy < 1)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      gammaRate Fam (N n) (θ n) x y ≤ (N n y : ℝ≥0∞) * ENNReal.ofReal C := by sorry

end BOLDSelect.Balance
