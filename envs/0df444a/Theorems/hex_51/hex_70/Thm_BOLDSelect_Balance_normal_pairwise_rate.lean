-- Prove2me | Theorems.hex_51.hex_70.Thm_BOLDSelect_Balance_normal_pairwise_rate
-- name    : BOLDSelect.Balance.normal_pairwise_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T02:20:42.487003+00:00
-- url     : https://prove2.me/theorems/517015f6-3ec2-5415-a37c-39fd1481f3b2
-- title:
--   Normal pairwise rate (4) and the normal optimality conditions (7)–(8)
-- statement:
--   This is the normal case of the pairwise large deviations rate (4), and of the rate ratio that enters the total balance condition (5).
--
--   Let each alternative $x$ have the normal sampling distribution $\mathcal N(\mu_x,\lambda_x^2)$ with $\lambda_x^2>0$, so that $I_x(u;\mu_x)=(u-\mu_x)^2/(2\lambda_x^2)$. Fix two alternatives $x^*$ and $x$ and positive weights $\alpha_{x^*},\alpha_x>0$. Let
--
--   $$
--   u^*=\frac{(\alpha_{x^*}/\lambda_{x^*}^2)\,\mu_{x^*}+(\alpha_x/\lambda_x^2)\,\mu_x}{\alpha_{x^*}/\lambda_{x^*}^2+\alpha_x/\lambda_x^2}.
--   $$
--
--   Then:
--
--   1. $u^*$ lies between $\mu_x$ and $\mu_{x^*}$ and solves (9): $\alpha_{x^*}D_{x^*}(u^*;\mu_{x^*})+\alpha_xD_x(u^*;\mu_x)=0$;
--   2. the infimum in (4) is attained exactly at $u^*$:
--   $$
--   \Gamma_x(\alpha_{x^*},\alpha_x;\mu)=\inf_{u\in[\mu_x,\mu_{x^*}]}\alpha_{x^*}I_{x^*}(u;\mu_{x^*})+\alpha_xI_x(u;\mu_x)=\frac{(\mu_{x^*}-\mu_x)^2}{2\bigl(\lambda_{x^*}^2/\alpha_{x^*}+\lambda_x^2/\alpha_x\bigr)},
--   $$
--   and every $u$ in the interval achieving this value equals $u^*$;
--   3. if $\mu_x\neq\mu_{x^*}$, the rate ratio appearing in (5) is
--   $$
--   \frac{I_{x^*}(u^*;\mu_{x^*})}{I_x(u^*;\mu_x)}=\frac{(\alpha_x/\lambda_x)^2}{(\alpha_{x^*}/\lambda_{x^*})^2}.
--   $$
--
--   Items 2 and 3 are what turn the optimality conditions (5)–(6) into their normal forms (7)–(8) (Example 1 of Glynn and Juneja 2004, quoted in the source). The individual balance (6) becomes equality of the closed forms in item 2. The total balance (5) becomes $(\alpha_{x^*}/\lambda_{x^*})^2=\sum_{x\neq x^*}(\alpha_x/\lambda_x)^2$.
--
--   **Formalization Note** The family is `Fam x θ = gaussianReal θ (s x)` with nonzero variances `s x` $=\lambda_x^2$; rates are used through their real parts `(rateI …).toReal`, which is harmless because the normal rate is finite.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, §2, equations (4)-(9) and the normal example (7)-(8), pp. 3370-3371 (citing Glynn and Juneja 2004, Example 1).

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem normal_pairwise_rate {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ) (s : Fin M → ℝ≥0)
    (hs : ∀ x, s x ≠ 0) (hFam : ∀ x θ, Fam x θ = gaussianReal θ (s x))
    (μ : Fin M → ℝ) (xstar x : Fin M) (α : Fin M → ℝ) (hαs : 0 < α xstar) (hαx : 0 < α x)
    (u₀ : ℝ) (hu₀ : u₀ = (α xstar / s xstar * μ xstar + α x / s x * μ x) /
      (α xstar / s xstar + α x / s x)) :
    u₀ ∈ Set.uIcc (μ x) (μ xstar) ∧
    α xstar * rateD Fam xstar u₀ (μ xstar) + α x * rateD Fam x u₀ (μ x) = 0 ∧
    α xstar * (rateI Fam xstar u₀ (μ xstar)).toReal + α x * (rateI Fam x u₀ (μ x)).toReal
      = (μ xstar - μ x) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)) ∧
    (∀ u ∈ Set.uIcc (μ x) (μ xstar),
      (μ xstar - μ x) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)) ≤
        α xstar * (rateI Fam xstar u (μ xstar)).toReal + α x * (rateI Fam x u (μ x)).toReal ∧
      (α xstar * (rateI Fam xstar u (μ xstar)).toReal + α x * (rateI Fam x u (μ x)).toReal
        = (μ xstar - μ x) ^ 2 / (2 * ((s xstar : ℝ) / α xstar + (s x : ℝ) / α x)) → u = u₀)) ∧
    (μ x ≠ μ xstar → (rateI Fam xstar u₀ (μ xstar)).toReal / (rateI Fam x u₀ (μ x)).toReal
      = (α x ^ 2 / s x) / (α xstar ^ 2 / s xstar)) := by sorry

end BOLDSelect.Balance
