-- Prove2me | Theorems.hex_d4.hex_60.Thm_BOLDSelect_Balance_normal_pairwise_rate_unique_minimizer
-- name    : BOLDSelect.Balance.normal_pairwise_rate_unique_minimizer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:17:26.0202+00:00
-- url     : https://prove2.me/theorems/d4605aeb-310d-5c14-bea5-b68d70d91677
-- title:
--   Normal: the infimum in (4) is attained at a unique point
-- statement:
--   **Normal outputs: the infimum in (4) is attained at a unique point.**
--
--   Consider $M$ alternatives with normal output distributions $N(\mu_x,\lambda_x^2)$, $\lambda_x^2>0$. The Cramér rate function is
--   $$I_x(u;\mu_x)=\frac{(u-\mu_x)^2}{2\lambda_x^2}.$$
--   Let $x^*$ be an alternative and $x$ another one with $\mu_x<\mu_{x^*}$, and let $\gamma_{x^*},\gamma_x>0$ be sampling proportions. The pairwise exponent (4) is
--   $$\Gamma_x(\gamma_{x^*},\gamma_x;\mu)=\inf_{u\in[\mu_x,\mu_{x^*}]}\ \gamma_{x^*}I_{x^*}(u;\mu_{x^*})+\gamma_xI_x(u;\mu_x).$$
--   Let $U$ be the precision-weighted mean
--   $$U=\frac{(\gamma_{x^*}/\lambda_{x^*}^2)\,\mu_{x^*}+(\gamma_x/\lambda_x^2)\,\mu_x}{\gamma_{x^*}/\lambda_{x^*}^2+\gamma_x/\lambda_x^2}.$$
--   Then:
--
--   1. $\mu_x<U<\mu_{x^*}$;
--   2. the infimum is attained at $U$;
--   3. $U$ is the only point of $[\mu_x,\mu_{x^*}]$ at which it is attained.
--
--   This confirms, for normal outputs (the paper's running example), the statement on p. 3371 that the infimum in (4) is achieved at a unique $u$. That uniqueness is what makes the root $u_{x^*,x}(\alpha_{x^*},\alpha_x)$ in the total balance condition (5) well defined. Substituting $U$ back gives the familiar value $(\mu_{x^*}-\mu_x)^2/\big(2(\lambda_{x^*}^2/\gamma_{x^*}+\lambda_x^2/\gamma_x)\big)$, which underlies (7)–(8).
--
--   **Formalization Note** The variance $\lambda_x^2$ is the parameter `s x : ℝ≥0` of `gaussianReal`, assumed nonzero. The rates are the platform's `rateE` (the Legendre transform of the log-MGF, read in $[0,\infty]$). "Attained at $v$" means that the objective's value at $v$ equals the infimum over the closed interval.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3371: Gamma_x(alpha_x*, alpha_x; mu) = inf over u in [mu_x, mu_x*] of alpha_x* I_x*(u; mu_x*) + alpha_x I_x(u; mu_x), eq. (4), and the claim that the infimum in (4) is achieved at a unique u; normal family (cf. Section 2 example, p. 3371)

import Theorems.hex_86.hex_e6.Thm_BOLDSelect_Balance_rateI_gaussian

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology

namespace BOLDSelect.Balance

theorem normal_pairwise_rate_unique_minimizer {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (s : Fin M → ℝ≥0) (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (xstar w : Fin M) (hw : μ w < μ xstar)
    (γ : Fin M → ℝ) (hγ : ∀ x, 0 < γ x) :
    let U := (γ xstar / (s xstar : ℝ) * μ xstar + γ w / (s w : ℝ) * μ w) /
      (γ xstar / (s xstar : ℝ) + γ w / (s w : ℝ))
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
