-- Prove2me | Theorems.hex_c8.hex_35.Thm_ReputationExit_assumption_3_prior_differentiable
-- name    : ReputationExit.assumption_3_prior_differentiable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T23:35:57.845683+00:00
-- url     : https://prove2.me/theorems/c83580cd-f022-59d7-84d5-2a1dc775f56a
-- title:
--   Assumption 3 with differentiable noise forces a differentiable prior density
-- statement:
--   Assumption 3 forces a differentiable prior whenever the noise density is differentiable (Luo, *Reputation in the Shadow of Exit*, Assumption 3 (2), p. 20).
--
--   **Setting.** In the regime game, the prior density of the regime strength is $p$ and the noise density is $q$. Given a signal $x$ and noise level $\varsigma>0$, the first-order belief has density
--
--   $$
--   p(\theta\mid x)=\frac{p(\theta)\,q\big((x-\theta)/\varsigma\big)}{\int p(t)\,q\big((x-t)/\varsigma\big)\,dt}.
--   $$
--
--   Assumption 3 (2) requires $\theta\mapsto p(\theta\mid x)$ to be strictly positive and differentiable for every $x$.
--
--   **Statement.** Suppose Assumption 3 holds at some noise level $\varsigma>0$ and $q$ is differentiable. Then $p$ is differentiable on $\mathbb R$, and so is $\log p$.
--
--   The source's Assumption 3 requires only that $p$ and $q$ be strictly positive, bounded and continuous (part (1)). Through part (2), however, it already imposes differentiability of the prior for every common choice of noise, Gaussian noise included. This narrows the regularity gap in the single-crossing step of Theorem 2: what part (2) leaves unspecified is the *uniformity* of the prior's derivative, not its existence.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Assumption 3 (Informational Regularity), parts (1)-(2), p. 20

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime
set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

/-- Luo, arXiv:2404.18884v8, Assumption 3 (2), p. 20 ("The conditional distribution F_θ(·|x) has strictly positive differentiable density"): when the noise density q is differentiable, Assumption 3 at any single noise level forces the prior density p, and hence log p, to be differentiable everywhere. -/
theorem assumption_3_prior_differentiable (G : RegimeGame) {ς : ℝ} (hς : 0 < ς) (hA3 : G.Assumption3 ς)
    (hqd : Differentiable ℝ G.q) :
    Differentiable ℝ G.p ∧ Differentiable ℝ (fun θ => Real.log (G.p θ)) := by sorry

end ReputationExit
