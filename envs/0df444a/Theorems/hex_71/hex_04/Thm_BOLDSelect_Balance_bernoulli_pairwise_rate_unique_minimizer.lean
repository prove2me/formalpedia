-- Prove2me | Theorems.hex_71.hex_04.Thm_BOLDSelect_Balance_bernoulli_pairwise_rate_unique_minimizer
-- name    : BOLDSelect.Balance.bernoulli_pairwise_rate_unique_minimizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:09:41.954585+00:00
-- url     : https://prove2.me/theorems/7104b4ac-8419-539e-a773-4baa48d0564d
-- title:
--   Bernoulli: the infimum in (4) is attained at a unique point
-- statement:
--   **Bernoulli outputs: the infimum in (4) is attained at a unique point.**
--
--   Consider $M$ alternatives with Bernoulli output distributions, alternative $x$ having success probability $p_x\in(0,1)$. The Cramér rate function is the Kullback–Leibler divergence
--   $$I_x(u;p_x)=u\log\frac{u}{p_x}+(1-u)\log\frac{1-u}{1-p_x},\qquad 0<u<1 .$$
--   Let $x^*$ be an alternative and $x$ another one with $p_x<p_{x^*}$, and let $\gamma_{x^*},\gamma_x>0$ be sampling proportions. The pairwise exponent (4) is
--   $$\Gamma_x(\gamma_{x^*},\gamma_x;p)=\inf_{u\in[p_x,p_{x^*}]}\ \gamma_{x^*}I_{x^*}(u;p_{x^*})+\gamma_xI_x(u;p_x).$$
--   Let $U$ be the point whose log-odds is the weighted average of the log-odds of $p_{x^*}$ and $p_x$:
--   $$\log\frac{U}{1-U}=\frac{\gamma_{x^*}\log\frac{p_{x^*}}{1-p_{x^*}}+\gamma_x\log\frac{p_x}{1-p_x}}{\gamma_{x^*}+\gamma_x},$$
--   that is, $U=(1+e^{-L})^{-1}$ with $L$ the right-hand side. Then:
--
--   1. $p_x<U<p_{x^*}$;
--   2. the infimum is attained at $U$;
--   3. $U$ is the only point of $[p_x,p_{x^*}]$ at which it is attained.
--
--   This confirms, for Bernoulli outputs, the paper's statement (p. 3371) that the infimum in (4) is achieved at a unique $u$. That uniqueness is what makes the root $u_{x^*,x}(\alpha_{x^*},\alpha_x)$ in the total balance condition (5) well defined. The paper singles out Bernoulli outputs as the discrete example its analysis is designed to cover (p. 3373).
--
--   **Formalization Note** The rates are the platform's `rateE` (the Legendre transform of the log-MGF, read in $[0,\infty]$) for the family $\theta\mapsto(1-\theta)\delta_0+\theta\delta_1$, with $\theta$ clamped to $[0,1]$. "Attained at $v$" means that the objective's value at $v$ equals the infimum over the closed interval.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3371: Gamma_x(alpha_x*, alpha_x; mu) = inf over u in [mu_x, mu_x*] of alpha_x* I_x*(u; mu_x*) + alpha_x I_x(u; mu_x), eq. (4), and the claim that the infimum in (4) is achieved at a unique u; Bernoulli family

import Theorems.hex_82.hex_af.Thm_BOLDSelect_Balance_rateI_bernoulli

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem bernoulli_pairwise_rate_unique_minimizer {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, Fam x θ = ENNReal.ofReal (1 - max 0 (min 1 θ)) • Measure.dirac (0 : ℝ) +
      ENNReal.ofReal (max 0 (min 1 θ)) • Measure.dirac (1 : ℝ))
    (p : Fin M → ℝ) (hp : ∀ x, 0 < p x ∧ p x < 1) (xstar w : Fin M) (hw : p w < p xstar)
    (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) :
    let U := (1 + Real.exp (-((γ xstar * Real.log (p xstar / (1 - p xstar)) +
      γ w * Real.log (p w / (1 - p w))) / (γ xstar + γ w))))⁻¹
    U ∈ Ioo (p w) (p xstar) ∧
      ENNReal.ofReal (γ xstar) * rateE Fam xstar U (p xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w U (p w) =
        (⨅ v ∈ Icc (p w) (p xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v (p xstar) +
          ENNReal.ofReal (γ w) * rateE Fam w v (p w)) ∧
      ∀ v ∈ Icc (p w) (p xstar),
        ENNReal.ofReal (γ xstar) * rateE Fam xstar v (p xstar) +
            ENNReal.ofReal (γ w) * rateE Fam w v (p w) =
          (⨅ v' ∈ Icc (p w) (p xstar), ENNReal.ofReal (γ xstar) * rateE Fam xstar v' (p xstar) +
            ENNReal.ofReal (γ w) * rateE Fam w v' (p w)) → v = U := by sorry

end BOLDSelect.Balance
