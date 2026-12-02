-- Prove2me | Theorems.hex_b8.hex_22.Thm_InfoRelaxTS_Gap_remark_7_gaussian_instance
-- name    : InfoRelaxTS.Gap.remark_7_gaussian_instance
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:45:21.898729+00:00
-- url     : https://prove2.me/theorems/b8227355-a02d-539a-b249-59f9a5558159
-- title:
--   Remark 7 (corrected): Gaussian bandit has $L=\sigma^2$ and $\sqrt\nu=\sigma/v$
-- statement:
--   This is Remark 7 of Min, Maglaras and Moallemi (the Gaussian instance of Theorem 3), stated with corrected constants.
--
--   **Setting.** Consider Gaussian rewards with known noise variance $\sigma^2>0$ in natural-exponential-family form (11). The base measure is $h=\mathcal N(0,\sigma^2)$ and the log-partition function is $A(\theta)=\sigma^2\theta^2/2$, for every arm.
--
--   **Claim.**
--
--   1. The model is normalized: $\int e^{\theta r}\,h(dr)=e^{A(\theta)}$.
--   2. It is $L$-smooth (59) with $L=\sigma^2$, and $\sigma^2$ is the smallest such constant: every $L$ with $A''\le L$ satisfies $\sigma^2\le L$.
--   3. Given $\theta$, the reward law is $\mathcal N(\sigma^2\theta,\sigma^2)$, so $\mu(\theta)=\sigma^2\theta$.
--   4. For every $\xi$ and $\nu>0$ the conjugate prior (12) is proper, and the induced prior of the mean reward is
--
--   $$
--   \mu(\theta)\sim\mathcal N\Big(\frac{\xi}{\nu},\ \frac{\sigma^2}{\nu}\Big).
--   $$
--
--   **Consequence.** A Gaussian prior $\mathcal N(m,v^2)$ on the mean reward corresponds to $\xi/\nu=m$ and $\nu=\sigma^2/v^2$. Hence the constants in Theorem 3 are $L=\sigma^2$ and $\sqrt\nu=\sigma/v$, and $\sqrt{L/\nu}=v$ is the prior standard deviation of the mean reward. The paper's Remark 7 states $L=\sigma$ and $\sqrt\nu=v/\sigma$. These are inconsistent with (11)–(12): with them, $\sqrt{L/\nu}=\sigma^{3/2}/v$ is not the prior standard deviation.
--
--   **Formalization Note** The noise variance $\sigma^2$ is `σ2 : ℝ≥0`; Gaussian laws are Mathlib's `gaussianReal mean variance`.
-- source:
--   Min, Maglaras, Moallemi, Thompson Sampling with Information Relaxation Penalties, arXiv:1902.04251v2, §4 Remark 7 (p. 27), with model (11)-(12) of §2.2 and smoothness condition (59)

import Mathlib
import Definitions.hex_85.hex_fe.Def_InfoRelaxTS_Gap_Setting

open MeasureTheory ProbabilityTheory NNReal

namespace InfoRelaxTS.Gap

theorem remark_7_gaussian_instance {K : ℕ} (M : NEFModel K) (σ2 : ℝ≥0) (hσ : σ2 ≠ 0)
    (hh : ∀ a, M.h a = gaussianReal 0 σ2)
    (hA : ∀ a, M.A a = fun θ => (σ2 : ℝ) * θ ^ 2 / 2) :
    IsNormalized M ∧ IsLSmooth M σ2 ∧ (∀ (a : Fin K) (L : ℝ), IsLSmooth M L → (σ2 : ℝ) ≤ L) ∧
    (∀ a θ, rewardLaw M a θ = gaussianReal ((σ2 : ℝ) * θ) σ2) ∧
    (∀ a (ξ ν : ℝ), 0 < ν → IsProperPrior M a (ξ, ν) ∧
      (prior M a (ξ, ν)).map (mu M a) = gaussianReal (ξ / ν) (Real.toNNReal ((σ2 : ℝ) / ν))) := by sorry

end InfoRelaxTS.Gap
