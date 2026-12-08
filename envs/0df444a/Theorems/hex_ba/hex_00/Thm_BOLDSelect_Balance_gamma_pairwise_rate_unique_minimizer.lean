-- Prove2me | Theorems.hex_ba.hex_00.Thm_BOLDSelect_Balance_gamma_pairwise_rate_unique_minimizer
-- name    : BOLDSelect.Balance.gamma_pairwise_rate_unique_minimizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:00:43.914176+00:00
-- url     : https://prove2.me/theorems/ba00f2ef-b4c8-56a9-b096-d041cf7d8bbd
-- title:
--   Gamma: the infimum in (4) is attained at a unique point
-- statement:
--   **Gamma outputs: the infimum in (4) is attained at a unique point.**
--
--   Consider $M$ alternatives with gamma output distributions: alternative $x$ has shape $k_x>0$ and mean $\mu_x>0$, so its Cramér rate function is
--   $$I_x(u;\mu_x)=k_x\Big(\frac{u}{\mu_x}-1-\log\frac{u}{\mu_x}\Big),\qquad u>0 .$$
--   Let $x^*$ be an alternative and $x$ another one with $\mu_x<\mu_{x^*}$, and let $\gamma_{x^*},\gamma_x>0$ be sampling proportions. The pairwise exponent (4) is
--   $$\Gamma_x(\gamma_{x^*},\gamma_x;\mu)=\inf_{u\in[\mu_x,\mu_{x^*}]}\ \gamma_{x^*}I_{x^*}(u;\mu_{x^*})+\gamma_x I_x(u;\mu_x).$$
--   Set
--   $$U=\frac{\gamma_{x^*}k_{x^*}+\gamma_x k_x}{\gamma_{x^*}k_{x^*}/\mu_{x^*}+\gamma_x k_x/\mu_x}.$$
--   Then:
--
--   1. $\mu_x<U<\mu_{x^*}$;
--   2. the infimum is attained at $U$;
--   3. $U$ is the only point of $[\mu_x,\mu_{x^*}]$ at which it is attained.
--
--   The paper asserts (p. 3371) that the infimum in (4) is attained at a unique $u$, which is what makes the root $u_{x^*,x}(\alpha_{x^*},\alpha_x)$ in the total balance condition (5) well defined. That assertion can fail for general families, whose rate functions may have affine pieces. This theorem confirms it for gamma outputs, including exponential outputs ($k_x=1$), and identifies the minimizer as a weighted harmonic mean of the two means.
--
--   **Formalization Note** The rates are the platform's `rateE` (the Legendre transform of the log-MGF, read in $[0,\infty]$) for the family $\theta\mapsto\mathrm{Gamma}(k_x,k_x/\theta)$. The objective is written in $[0,\infty]$, and "attained at $v$" means that its value at $v$ equals the infimum over the closed interval.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3371: Gamma_x(alpha_x*, alpha_x; mu) = inf over u in [mu_x, mu_x*] of alpha_x* I_x*(u; mu_x*) + alpha_x I_x(u; mu_x), eq. (4), and the claim that the infimum in (4) is achieved at a unique u; gamma family

import Theorems.hex_b2.hex_67.Thm_BOLDSelect_Balance_rateI_gamma

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem gamma_pairwise_rate_unique_minimizer {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (k : Fin M → ℝ) (hk : ∀ x, 0 < k x)
    (hFam : ∀ x θ, Fam x θ = if 0 < θ then gammaMeasure (k x) (k x / θ) else Measure.dirac θ)
    (μ : Fin M → ℝ) (hμpos : ∀ x, 0 < μ x) (xstar w : Fin M) (hw : μ w < μ xstar)
    (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) :
    let U := (γ xstar * k xstar + γ w * k w) / (γ xstar * k xstar / μ xstar + γ w * k w / μ w)
    U ∈ Ioo (μ w) (μ xstar) ∧
      ENNReal.ofReal (γ xstar) * rateE Fam xstar U (μ xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w U (μ w) =
        (⨅ v ∈ Icc (μ w) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w v (μ w)) ∧
      ∀ v ∈ Icc (μ w) (μ xstar),
        ENNReal.ofReal (γ xstar) * rateE Fam xstar v (μ xstar) +
            ENNReal.ofReal (γ w) * rateE Fam w v (μ w) =
          (⨅ v' ∈ Icc (μ w) (μ xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v' (μ xstar) +
            ENNReal.ofReal (γ w) * rateE Fam w v' (μ w)) → v = U := by sorry

end BOLDSelect.Balance
