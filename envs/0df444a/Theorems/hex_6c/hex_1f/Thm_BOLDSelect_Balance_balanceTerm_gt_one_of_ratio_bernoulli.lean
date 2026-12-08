-- Prove2me | Theorems.hex_6c.hex_1f.Thm_BOLDSelect_Balance_balanceTerm_gt_one_of_ratio_bernoulli
-- name    : BOLDSelect.Balance.balanceTerm_gt_one_of_ratio_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:01:10.805304+00:00
-- url     : https://prove2.me/theorems/6c1f5b23-92c7-57fe-96d5-750b47fade17
-- title:
--   Bernoulli: the balance ratio $I_x/I_y$ exceeds 1 when $y$ is sampled $L$ times more than $x$
-- statement:
--   For Bernoulli outputs, a balance term $I_x/I_y$ exceeds $1$ as soon as $y$ has received a large enough multiple of $x$'s samples, along any sequence of sample means converging to distinct positive limits.
--
--   Let every alternative have Bernoulli outputs. Consider two alternatives $x,y$ along a sequence of times $n$, with sample counts $N^n_x,N^n_y$, sample means $\theta^n_x\to\mu_x$ and $\theta^n_y\to\mu_y$, where $\mu_x,\mu_y\in(0,1)$ and $\mu_x\ne\mu_y$. Let $u^n=u^n_{x,y}$ be the root of (10), and $I_z(u;\theta)=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta}$. Then there is a constant $L>0$ such that, for all sufficiently large $n$,
--   $$L\,N^n_x\le N^n_y\ \text{ and }\ N^n_y>0\quad\Longrightarrow\quad \frac{I_x(u^n;\theta^n_x)}{I_y(u^n;\theta^n_y)}>1 .$$
--
--   In the analysis of BOLD (Section 4, pp. 3373–3375), this is the fact that an alternative sampled far more often than another drives the corresponding balance term above the level $1$ at which the BOLD criteria (12)–(13) switch. It is the Bernoulli case of the platform's general result `balanceTerm_gt_one_of_ratio`, which needs a parameter-space hypothesis that Bernoulli outputs do not satisfy.
--
--   **Formalization Note** The ratio is `rateE Fam x u (θ n x) / rateE Fam y u (θ n y)` in $[0,\infty]$, with $u$ = `root Fam (N n) (θ n) x y`. When $N^n_x=0$ the denominator vanishes and the ratio is $\infty$. The family is $\theta\mapsto(1-\bar\theta)\delta_0+\bar\theta\delta_1$ with $\bar\theta$ the clamp of $\theta$ to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4, pp. 3373-3375, analysis of BOLD (proofs of Theorems 1-3): heavily sampled alternatives push the balance terms I_x*(u)/I_x(u) across the level 1 of criterion (12); root u of (10), p. 3372; Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem balanceTerm_gt_one_of_ratio_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (x y : Fin M) (μx μy : ℝ) (hμx : 0 < μx ∧ μx < 1)
    (hμy : 0 < μy ∧ μy < 1) (hne : μx ≠ μy)
    (hθx : Tendsto (fun n => θ n x) atTop (𝓝 μx))
    (hθy : Tendsto (fun n => θ n y) atTop (𝓝 μy)) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ n in atTop, L * N n x ≤ N n y → 0 < N n y →
      1 < rateE Fam x (root Fam (N n) (θ n) x y) (θ n x) /
        rateE Fam y (root Fam (N n) (θ n) x y) (θ n y) := by sorry

end BOLDSelect.Balance
