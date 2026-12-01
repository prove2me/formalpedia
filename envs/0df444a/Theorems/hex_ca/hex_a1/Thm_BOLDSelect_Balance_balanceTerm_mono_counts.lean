-- Prove2me | Theorems.hex_ca.hex_a1.Thm_BOLDSelect_Balance_balanceTerm_mono_counts
-- name    : BOLDSelect.Balance.balanceTerm_mono_counts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:36:19.106882+00:00
-- url     : https://prove2.me/theorems/caa1d6f1-2beb-59b2-9bab-1bde1515190a
-- title:
--   The balance term $I_b(u_{b,x})/I_x(u_{b,x})$ decreases in $N_b$ and increases in $N_x$
-- statement:
--   Let $b$ and $x$ be two alternatives with parameters $\theta_x<\theta_b$, both laws having their parameter as mean, and let the segment $[\theta_x,\theta_b]$ lie in both effective domains. Suppose $u\mapsto D_b(u;\theta_b)$ and $u\mapsto D_x(u;\theta_x)$ are strictly increasing on $[\theta_x,\theta_b]$, i.e. both rate functions are strictly convex there; this makes the solution of (10) unique. Let $N,N'$ be two vectors of sample sizes with
--   $$
--   N_b\le N'_b,\qquad N'_x\le N_x,\qquad N'_b>0,
--   $$
--   and let $u$ and $u'$ be the solutions of (10) for $N$ and $N'$. Then the corresponding term of the left side of (12) can only decrease:
--   $$
--   \frac{I_b(u';\theta_b)}{I_x(u';\theta_x)}\;\le\;\frac{I_b(u;\theta_b)}{I_x(u;\theta_x)} .
--   $$
--
--   Giving $b$ more samples, or $x$ fewer, moves the solution of (10) toward $\theta_b$. This makes the balance term between $b=x^*$ and $x$ nonincreasing in $N_{x^*}$ and nondecreasing in $N_x$. The paper uses this monotone dependence in its discussion of Theorem 3 (sampling $x^*$ decreases $\Delta^n$, sampling a suboptimal alternative increases it).
--
--   **Formalization Note** Ratios are computed in $[0,\infty]$ as in `balanceSum`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §3 eq. (10)-(12), p. 3371-3372 (uniqueness of u asserted p. 3371); §4 discussion of Theorem 3, p. 3374

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace BOLDSelect.Balance

theorem balanceTerm_mono_counts {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (N N' : Fin M → ℕ) (θ : Fin M → ℝ)
    (b x : Fin M) (hlt : θ x < θ b)
    (hib : Integrable id (Fam b (θ b))) (hmb : ∫ t, t ∂(Fam b (θ b)) = θ b)
    (hix : Integrable id (Fam x (θ x))) (hmx : ∫ t, t ∂(Fam x (θ x)) = θ x)
    (hdb : ∀ u ∈ Icc (θ x) (θ b), (u, θ b) ∈ effDom Fam b)
    (hdx : ∀ u ∈ Icc (θ x) (θ b), (u, θ x) ∈ effDom Fam x)
    (hsb : StrictMonoOn (fun u => rateD Fam b u (θ b)) (Icc (θ x) (θ b)))
    (hsx : StrictMonoOn (fun u => rateD Fam x u (θ x)) (Icc (θ x) (θ b)))
    (hNb : N b ≤ N' b) (hNx : N' x ≤ N x) (hpos : 0 < N' b) :
    rateE Fam b (root Fam N' θ b x) (θ b) / rateE Fam x (root Fam N' θ b x) (θ x) ≤
      rateE Fam b (root Fam N θ b x) (θ b) / rateE Fam x (root Fam N θ b x) (θ x) := by sorry

end BOLDSelect.Balance
