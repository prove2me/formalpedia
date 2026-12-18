-- Prove2me | Theorems.hex_7f.hex_d8.Thm_ReputationExit_threshold_small_noise
-- name    : ReputationExit.threshold_small_noise
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:50:15.878151+00:00
-- url     : https://prove2.me/theorems/7fd8bb37-7a48-5599-acec-2f2e365f5a2b
-- title:
--   Vanishing noise: the critical state of a cutoff profile converges to the cutoff
-- statement:
--   Consider the regime-change global game of Section 5. The noise density $q$ is strictly positive and integrable with $\int q=1$, and $Q(t)=\int_{-\infty}^t q$ is its CDF. Fix a signal cutoff $x\in\mathbb R$ and let every dissident attack exactly when his signal is below $x$. At noise level $\varsigma>0$ the aggregate attack at strength $\theta$ is
--
--   $$
--   A_\varsigma(\theta)=\int \mathbf 1\{\theta+\varsigma e<x\}\,q(e)\,de = Q\!\left(\frac{x-\theta}{\varsigma}\right).
--   $$
--
--   Suppose that for every $\varsigma>0$ the number $\hat\theta(\varsigma)$ is the regime-change threshold of this profile, i.e. $\theta\le A_\varsigma(\theta)$ if and only if $\theta\le\hat\theta(\varsigma)$. Then, as the noise vanishes,
--
--   $$
--   \lim_{\varsigma\downarrow0}\hat\theta(\varsigma)=\max\{0,\min\{x,1\}\}.
--   $$
--
--   In particular, for a cutoff $x\in[0,1]$ the critical state converges to the signal cutoff itself. This is the first step in the proof of Theorem 2 (p. 36 of the source): as $\varsigma\to0$ the conditional law of signals given the state collapses to $\delta_\theta$, so the attack mass becomes the step function $\mathbf 1\{\theta<x\}$, and the critical state at the risk-dominant cutoff $x^*(c)\to\frac1{1+c}$ is itself $\frac1{1+c}$.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Proof of Theorem 2, p. 36 ("F_x(·|θ) converges to δ_θ as ς→0 ... Since θ*(c) is continuous and zeros F_x(1/(1+c*)|θ) − θ, this implies θ*(c) = 1/(1+c)")

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem threshold_small_noise (G : RegimeGame) (hqpos : ∀ x, 0 < G.q x)
    (hqi : Integrable G.q) (hq1 : ∫ x, G.q x = 1) (x : ℝ) (θh : ℝ → ℝ)
    (hθh : ∀ ς > 0, ∀ θ, θ ≤ G.attackMass ς (RegimeGame.cutoff x).1 θ ↔ θ ≤ θh ς) :
    Tendsto θh (𝓝[>] 0) (𝓝 (max 0 (min x 1))) := by sorry
