-- Prove2me | Theorems.hex_b7.hex_68.Thm_InfoRelaxTS_Gap_eq_14_34_nef_means
-- name    : InfoRelaxTS.Gap.eq_14_34_nef_means
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:25:55.880297+00:00
-- url     : https://prove2.me/theorems/b768dc9b-3e07-587f-8195-a6b188383f9f
-- title:
--   Eqs. (14), (34): $\mu_a=A_a'$, $\bar\mu_a=\xi_a/\nu_a$, $\hat\mu_{a,n}=(\xi_a+\sum_{i\le n}R_{a,i})/(\nu_a+n)$
-- statement:
--   These are the closed forms (14) and (34) of Min, Maglaras and Moallemi for the mean-reward metrics of a natural exponential family with conjugate prior.
--
--   Arm $a$ has rewards with law $h_a(dr)\exp(\theta r-A_a(\theta))$ (11) and conjugate prior $\mathcal P_a(\xi_a,\nu_a)$ with density proportional to $\exp(\xi_a\theta-\nu_aA_a(\theta))$ (12). Assume the normalization (11) and the $L$-smoothness of every $A_b$ (59), and assume that every prior belief $y_b=(\xi_b,\nu_b)$ is proper. Then:
--
--   1. the conditional mean reward is the derivative of the log-partition function, $\mu_a(\theta)=A_a'(\theta)$ for every $\theta$;
--   2. the predictive mean reward is $\bar\mu_a(\xi_a,\nu_a)=\xi_a/\nu_a$;
--   3. for every $n\ge0$, almost surely under the outcome law $\mathcal I(y)$,
--   $$
--   \hat\mu_{a,n}(\omega)=\frac{\xi_a+R_{a,1}+\dots+R_{a,n}}{\nu_a+n}.
--   $$
--
--   Item 3, the case $n=T-1$ of (34), shows that sampling $\hat\mu_{a,T-1}$ only requires the sum of $T-1$ future rewards, which keeps the IRS.FH policy as cheap as Thompson sampling.
--
--   **Formalization Note** `muHat M y a n ω` is defined as the predictive mean at the updated belief $(\xi_a+\sum_{i\le n}R_{a,i},\ \nu_a+n)$ (13). The identity in item 3 holds almost surely because that posterior belief is proper for almost every outcome, not for every real reward sequence.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, Section 2.2 eq. (14), p. 7, and Section 3.2 eq. (34), p. 19

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem eq_14_34_nef_means {K : ℕ} (M : NEFModel K) (L : ℝ) (hnorm : IsNormalized M)
    (hsmooth : IsLSmooth M L)
    (y : Fin K → ℝ × ℝ) (hall : ∀ b, IsProperPrior M b (y b)) (a : Fin K) (n : ℕ) :
    (∀ θ, mu M a θ = deriv (M.A a) θ) ∧
    muBar M a (y a) = (y a).1 / (y a).2 ∧
    ∀ᵐ ω ∂(I M y), muHat M y a n ω =
      ((y a).1 + ∑ i ∈ Finset.range n, (ω a).2 i) / ((y a).2 + n) := by sorry

end InfoRelaxTS.Gap
