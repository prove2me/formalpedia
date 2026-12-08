-- Prove2me | Theorems.hex_b0.hex_d7.Thm_BOLDSelect_Balance_balanceTerm_mono_counts_poisson
-- name    : BOLDSelect.Balance.balanceTerm_mono_counts_poisson
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T18:21:05.439143+00:00
-- url     : https://prove2.me/theorems/b0d7a957-0b03-5708-936a-5a14132fdb9b
-- title:
--   Poisson: the balance term of (12) is monotone in the sample sizes
-- statement:
--   For Poisson outputs, the term of the balance sum (12) belonging to a suboptimal alternative $x$ is monotone in the sample sizes: it does not increase when the leader $b$ gets more samples or $x$ gets fewer.
--
--   Let every alternative have Poisson outputs, so that $I(u;\theta)=u\log(u/\theta)-u+\theta$ for $u,\theta>0$. Fix two alternatives $b$ and $x$ with parameters $0<\theta_x<\theta_b$. Let $N$ and $N'$ be two vectors of sample sizes with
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
--   This is the Poisson case of the platform's general result `balanceTerm_mono_counts`. The general result assumes effective-domain and strict-convexity hypotheses. Here they are not needed: positivity of $\theta_x$ and $\theta_x<\theta_b$ are enough.
--
--   **Formalization Note** Ratios are computed in $[0,\infty]$, as in `balanceSum`. When $N_b=0$, the solution of (10) is $\theta_x$ and the right-hand side is $+\infty$. When $N'_x=0$, the left-hand side is $0$. The family is $\theta\mapsto\mathrm{Poisson}(\theta)$, pushed forward to $\mathbb R$; the convention is a Dirac mass at $\theta$ when $\theta\le0$.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 3, pp. 3371-3372, eqs. (10)-(12); Section 4, p. 3374, discussion of Theorem 3 (sampling x* decreases the left side of (12), sampling a suboptimal alternative increases it); Poisson family

import Theorems.hex_8d.hex_31.Thm_BOLDSelect_Balance_rateI_poisson
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem balanceTerm_mono_counts_poisson {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ =
      if 0 < θ then (poissonMeasure θ.toNNReal).map (Nat.cast : ℕ → ℝ) else Measure.dirac θ)
    (N N' : Fin M → ℕ) (θ : Fin M → ℝ) (b x : Fin M) (hθx : 0 < θ x) (hlt : θ x < θ b)
    (hNb : N b ≤ N' b) (hNx : N' x ≤ N x) (hpos : 0 < N' b) :
    rateE Fam b (root Fam N' θ b x) (θ b) / rateE Fam x (root Fam N' θ b x) (θ x) ≤
      rateE Fam b (root Fam N θ b x) (θ b) / rateE Fam x (root Fam N θ b x) (θ x) := by sorry

end BOLDSelect.Balance
