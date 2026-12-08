-- Prove2me | Theorems.hex_6f.hex_1d.Thm_BOLDSelect_Balance_balanceTerm_mono_counts_bernoulli
-- name    : BOLDSelect.Balance.balanceTerm_mono_counts_bernoulli
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:23:23.097886+00:00
-- url     : https://prove2.me/theorems/6f1dd6b8-a5c2-5c30-b2f7-666c57f3e82b
-- title:
--   Bernoulli: the balance term of (12) is monotone in the sample sizes
-- statement:
--   For Bernoulli outputs, the term of the balance sum (12) belonging to a suboptimal alternative $x$ is monotone in the sample sizes: it does not increase when the leader $b$ gets more samples or $x$ gets fewer.
--
--   Let every alternative have Bernoulli outputs. The rate function is then the Bernoulli Kullback–Leibler divergence
--
--   $$
--   I(u;\theta)=K(u,\theta)=u\log\frac{u}{\theta}+(1-u)\log\frac{1-u}{1-\theta},\qquad u,\theta\in(0,1).
--   $$
--
--   Fix two alternatives $b$ and $x$ with success probabilities $0<\theta_x<\theta_b<1$. Let $N$ and $N'$ be two vectors of sample sizes with
--
--   $$
--   N_b\le N'_b,\qquad N'_x\le N_x,\qquad N'_b>0,
--   $$
--
--   and let $u$ and $u'$ be the solutions of equation (10) for the pair $(b,x)$ under $N$ and $N'$. Then
--
--   $$
--   \frac{I_b(u';\theta_b)}{I_x(u';\theta_x)}\;\le\;\frac{I_b(u;\theta_b)}{I_x(u;\theta_x)} .
--   $$
--
--   Giving $b$ more samples, or $x$ fewer, moves the solution of (10) toward $\theta_b$, and this can only decrease the balance term. With $b=x^*$, the term is nonincreasing in $N_{x^*}$ and nondecreasing in $N_x$. The paper's discussion of Theorem 3 (p. 3374) uses this: sampling $x^*$ decreases the left side of (12), and sampling a suboptimal alternative increases it.
--
--   This is the Bernoulli case of the platform's general result `balanceTerm_mono_counts`. The general result assumes effective-domain and strict-convexity hypotheses. Here they are not needed: $0<\theta_x<\theta_b<1$ is enough.
--
--   **Formalization Note** Ratios are computed in $[0,\infty]$, as in `balanceSum`. When $N_b=0$, the solution of (10) is $\theta_x$ and the right-hand side is $+\infty$. When $N'_x=0$, the left-hand side is $0$. The family is the two-point law $(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, pp. 3371-3372, eqs. (10)-(12); Section 4, p. 3374, discussion of Theorem 3 (sampling x* decreases the left side of (12), sampling a suboptimal alternative increases it); Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem balanceTerm_mono_counts_bernoulli {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (N N' : Fin M → ℕ) (θ : Fin M → ℝ) (b x : Fin M) (hθx : 0 < θ x) (hlt : θ x < θ b)
    (hθb : θ b < 1) (hNb : N b ≤ N' b) (hNx : N' x ≤ N x) (hpos : 0 < N' b) :
    rateE Fam b (root Fam N' θ b x) (θ b) / rateE Fam x (root Fam N' θ b x) (θ x) ≤
      rateE Fam b (root Fam N θ b x) (θ b) / rateE Fam x (root Fam N θ b x) (θ x) := by sorry

end BOLDSelect.Balance
