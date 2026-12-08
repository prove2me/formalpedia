-- Prove2me | Theorems.hex_77.hex_27.Thm_BOLDSelect_Balance_balanceTerm_strict_gap_bernoulli
-- name    : BOLDSelect.Balance.balanceTerm_strict_gap_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:00:54.586497+00:00
-- url     : https://prove2.me/theorems/7727fc21-7ad0-58ee-a080-98eabdf4d122
-- title:
--   Bernoulli: the balance ratio $I_x/I_y$ gains a uniform amount when $y$'s sampling share grows
-- statement:
--   For Bernoulli outputs, each term of the total-balance sum $\Delta^n$ increases by a uniform amount when the sampling proportion of the suboptimal alternative increases by a fixed amount, with the sample means held near the true means.
--
--   Let every alternative have Bernoulli outputs, and let $x,y$ be two alternatives whose true means satisfy $0<\mu_y<\mu_x<1$. Fix proportion bounds $0<\ell_0$ and $\ell_1<1$. For counts $N$ and sample means $\theta$, let $u=u_{x,y}(N,\theta)$ be the root of (10), and write the ratio
--   $$R(N,\theta)=\frac{I_x(u;\theta_x)}{I_y(u;\theta_y)},\qquad I_z(u;\theta)=u\log\frac u\theta+(1-u)\log\frac{1-u}{1-\theta} .$$
--   Then there is a radius $r>0$ with the following property. For every $\delta>0$ there is $\eta>0$ such that
--   $$R(N,\theta)+\eta\le R(N',\theta)$$
--   whenever:
--
--   1. $\theta_x\in[\mu_x-r,\mu_x+r]$ and $\theta_y\in[\mu_y-r,\mu_y+r]$;
--   2. the proportions $\lambda=\frac{N_y}{N_x+N_y}$ and $\lambda'=\frac{N'_y}{N'_x+N'_y}$ both lie in $[\ell_0,\ell_1]$;
--   3. $\lambda+\delta\le\lambda'$.
--
--   This is the Bernoulli case of the comparison behind the balance arguments in the proofs of Theorems 3 and 4 (pp. 3374–3375). Giving $y$ a larger share of the samples moves the root $u$ toward $\theta_y$, which strictly increases the ratio, and the increase is uniform. The general platform result `balanceTerm_strict_gap` needs a parameter-space hypothesis that Bernoulli outputs do not satisfy, so this case is stated and proved separately.
--
--   **Formalization Note** The ratio is `rateE Fam x u (θ x) / rateE Fam y u (θ y)` in $[0,\infty]$, with $u$ = `root Fam N θ x y`, and $\eta$ enters as `ENNReal.ofReal η`. The family is $\theta\mapsto(1-\bar\theta)\delta_0+\bar\theta\delta_1$ with $\bar\theta$ the clamp of $\theta$ to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 4, pp. 3374-3375, outlines of the proofs of Theorems 3 and 4 (balance of Delta^n = sum_(x != x*) I^n_x*(u^n_(x*,x)) / I^n_x(u^n_(x*,x)) and of the ratios Gamma^n_(x*,y)/Gamma^n_(x*,z)); root u of (10), p. 3372; Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem balanceTerm_strict_gap_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (x y : Fin M) (μx μy : ℝ) (hμy : 0 < μy) (hxy : μy < μx) (hμx : μx < 1) (l0 l1 : ℝ)
    (hl0 : 0 < l0) (hl1 : l1 < 1) :
    ∃ r > 0, ∀ δ > 0, ∃ η > 0, ∀ (N N' : Fin M → ℕ) (θ : Fin M → ℝ),
      θ x ∈ Icc (μx - r) (μx + r) → θ y ∈ Icc (μy - r) (μy + r) →
      (N y : ℝ) / (N x + N y) ∈ Icc l0 l1 → (N' y : ℝ) / (N' x + N' y) ∈ Icc l0 l1 →
      (N y : ℝ) / (N x + N y) + δ ≤ (N' y : ℝ) / (N' x + N' y) →
      rateE Fam x (root Fam N θ x y) (θ x) / rateE Fam y (root Fam N θ x y) (θ y) +
          ENNReal.ofReal η ≤
        rateE Fam x (root Fam N' θ x y) (θ x) / rateE Fam y (root Fam N' θ x y) (θ y) := by sorry

end BOLDSelect.Balance
