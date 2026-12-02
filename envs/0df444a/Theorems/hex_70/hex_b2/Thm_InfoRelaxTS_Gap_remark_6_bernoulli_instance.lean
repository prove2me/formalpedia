-- Prove2me | Theorems.hex_70.hex_b2.Thm_InfoRelaxTS_Gap_remark_6_bernoulli_instance
-- name    : InfoRelaxTS.Gap.remark_6_bernoulli_instance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:51:20.277099+00:00
-- url     : https://prove2.me/theorems/70b270a6-e406-56f8-bf25-16c715ae8c94
-- title:
--   Remark 6: Bernoulli bandit has $L\le 1/4$ and $\nu=\alpha+\beta$
-- statement:
--   This is Remark 6 of Min, Maglaras and Moallemi (the Bernoulli instance of Theorem 3), with the sharp smoothness constant.
--
--   **Setting.** Consider Bernoulli rewards in natural-exponential-family form (11). The base measure is $h=\delta_0+\delta_1$ and the log-partition function is $A(\theta)=\log(1+e^\theta)$, for every arm.
--
--   **Claim.**
--
--   1. The model is normalized: $\int e^{\theta r}h(dr)=1+e^\theta=e^{A(\theta)}$.
--   2. It is $L$-smooth (59) with $L=\tfrac12$, as stated in the paper. In fact it is $\tfrac14$-smooth, since $A''(\theta)=\sigma(\theta)(1-\sigma(\theta))\le\tfrac14$, and $\tfrac14$ is the smallest such constant.
--   3. The mean reward is the logistic function: $\mu(\theta)=\sigma(\theta)=1/(1+e^{-\theta})$.
--   4. For $0<\xi<\nu$ the conjugate prior (12) is proper, and the induced prior of the mean reward is a Beta law:
--
--   $$
--   \mu(\theta)\sim\mathrm{Beta}(\xi,\ \nu-\xi).
--   $$
--
--   **Consequence.** A $\mathrm{Beta}(\alpha,\beta)$ prior on the success probability corresponds to the hyperparameter $(\xi,\nu)=(\alpha,\alpha+\beta)$, so $\sqrt\nu=\sqrt{\alpha+\beta}$, as stated in Remark 6. The constant $L=\tfrac12$ printed there is valid; $L=\tfrac14$ is sharp and improves the bounds of Theorem 3 by a factor $\sqrt2$.
--
--   **Formalization Note** $\sigma$ is Mathlib's `Real.sigmoid` and $\mathrm{Beta}(\alpha,\beta)$ is `betaMeasure α β`.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, §4 Remark 6 (p. 27), with model (11)-(12) of §2.2 and smoothness condition (59)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory

namespace InfoRelaxTS.Gap

theorem remark_6_bernoulli_instance {K : ℕ} (M : NEFModel K)
    (hh : ∀ a, M.h a = Measure.dirac 0 + Measure.dirac 1)
    (hA : ∀ a, M.A a = fun θ => Real.log (1 + Real.exp θ)) :
    IsNormalized M ∧ IsLSmooth M (1 / 2) ∧ IsLSmooth M (1 / 4) ∧
    (∀ (a : Fin K) (L : ℝ), IsLSmooth M L → 1 / 4 ≤ L) ∧
    (∀ a, mu M a = Real.sigmoid) ∧
    (∀ a (ξ ν : ℝ), 0 < ξ → ξ < ν →
      IsProperPrior M a (ξ, ν) ∧ (prior M a (ξ, ν)).map (mu M a) = betaMeasure ξ (ν - ξ)) := by sorry

end InfoRelaxTS.Gap
