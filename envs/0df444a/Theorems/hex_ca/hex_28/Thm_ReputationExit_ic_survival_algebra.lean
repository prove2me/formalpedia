-- Prove2me | Theorems.hex_ca.hex_28.Thm_ReputationExit_ic_survival_algebra
-- name    : ReputationExit.ic_survival_algebra
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:28:24.971522+00:00
-- url     : https://prove2.me/theorems/ca280d7a-af2c-5344-b0f5-d6f24fb213a5
-- title:
--   Incentive compatibility as a survival-gap inequality
-- statement:
--   This is the incentive-compatibility algebra in the proof of Theorem 2 (Appendix, p. 36).
--
--   Let $f_0 = P_\theta(0) \in [0,1)$ be the survival probability under the static Nash posture $c = 0$. Let $f = P_\theta(c^*) \in [0,1)$ be the survival probability under the commitment posture $c^*$, and let $k = \kappa(c^*)$ be its cost. The repeated value of a posture with survival probability $f$ and stage payoff $f(1-k)$ is $\frac{f(1-k)}{1-f}$. The posture beats static Nash exactly when
--   $$\frac{f_0}{1-f_0} \le \frac{f(1-k)}{1-f} \quad\Longleftrightarrow\quad k\, f\,(1-f_0) \le f - f_0 .$$
--
--   Moreover, the condition used in the paper,
--   $$f - f_0 \ge k\,(1-f_0) \qquad (k \ge 0),$$
--   implies the incentive constraint. Since $f \le 1$, it is a sufficient condition. It is equivalent only when $f = 1$ or $k(1-f_0) = 0$.
--
--   This is the inequality that reduces incentive compatibility to the survival gap $P_\theta(c^*) - P_\theta(0)$. That gap is then controlled by Chebyshev's inequality as the prior variance vanishes.
-- source:
--   Reputation in the Shadow of Exit (mission resource paper), Appendix, proof of Theorem 2, p. 36 ("Some algebra implies that incentive compatibility is equivalent to the requirement P(c*) - P(0) >= kappa(c*)[1 - P(0)]")

import Mathlib.Tactic.Linarith
import Mathlib.Data.Real.Basic

set_option autoImplicit false

namespace ReputationExit

theorem ic_survival_algebra (f f0 k : ℝ) (hf0 : 0 ≤ f0) (hf01 : f0 < 1)
    (hf : 0 ≤ f) (hf1 : f < 1) :
    (f0 / (1 - f0) ≤ f * (1 - k) / (1 - f) ↔ k * f * (1 - f0) ≤ f - f0) ∧
      (k * (1 - f0) ≤ f - f0 → 0 ≤ k → f0 / (1 - f0) ≤ f * (1 - k) / (1 - f)) := by sorry
