-- Prove2me | Theorems.hex_6e.hex_2c.Thm_ReputationExit_posterior_cdf_shift
-- name    : ReputationExit.posterior_cdf_shift
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:46:32.489576+00:00
-- url     : https://prove2.me/theorems/6e2cf765-f4ae-5ddf-93f2-77a4017ff1f1
-- title:
--   Posterior at a shifted signal as a reweighted posterior
-- statement:
--   This identity compares the dissidents' posterior beliefs at two nearby signals in the regime-change game of Section 5. It is the first step in proving that the cutoff gain $\Phi(c,\cdot)$ has a unique zero (Proposition 5, p. 36).
--
--   Let the prior density $p$ be strictly positive, and fix the noise level $\varsigma$, a signal $y$, a shift $h$, a level $a$, and a slope $b \in \mathbb R$. Write
--   $$w_y(\theta) = p(\theta)\, q\!\left(\frac{y-\theta}{\varsigma}\right)$$
--   for the unnormalized posterior weight of the state $\theta$ given the signal $y$, and
--   $$g(\theta) = \frac{p(\theta+h)}{e^{bh}\,p(\theta)} - 1$$
--   for the relative distortion of the prior under the translation by $h$, after removing the linear trend $b$. Then the posterior distribution function at the shifted signal $y+h$ satisfies
--   $$F_\theta(a \mid y+h) = \frac{\int_{-\infty}^{a-h} w_y(\theta)\,\big(1+g(\theta)\big)\,d\theta}{\int_{\mathbb R} w_y(\theta)\,\big(1+g(\theta)\big)\,d\theta}.$$
--
--   So moving the signal by $h$ is the same as moving the event by $-h$ and reweighting the posterior at $y$ by $1+g$. When $\log p$ is close to linear with slope $b$, the weight $g$ is small.
-- source:
--   Reputation in the Shadow of Exit (mission resource paper), Section 5.1 (posterior F_theta(.|x)) and Appendix, proof of Proposition 5, p. 36 (uniqueness of the zero of Phi); auxiliary identity

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem posterior_cdf_shift (G : RegimeGame) {ς : ℝ} (hppos : ∀ x, 0 < G.p x) (y h a b : ℝ) :
    G.condCdfTheta ς (y + h) a =
      (∫ θ in Iic (a - h), G.postWeight ς y θ * (1 + (G.p (θ + h) / (Real.exp (b * h) * G.p θ) - 1))) /
        (∫ θ, G.postWeight ς y θ * (1 + (G.p (θ + h) / (Real.exp (b * h) * G.p θ) - 1))) := by sorry
