-- Prove2me | Theorems.hex_87.hex_51.Thm_ReputationExit_ic_limit_algebra
-- name    : ReputationExit.ic_limit_algebra
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T13:21:19.421003+00:00
-- url     : https://prove2.me/theorems/87511738-b2b5-5fdc-98b5-9bb83a7de6ef
-- title:
--   Incentive constraint from vanishing survival bounds
-- statement:
--   This is the algebra that turns the two Chebyshev survival bounds into a verdict on the long-run player's incentive constraint in the proof of Theorem 2.
--
--   Let $f = P_\theta(c^*)$ be the survival probability when the long-run player commits to $c^*$, let $f_0 = P_\theta(0)$ be the survival probability at zero cost, and let $\kappa = \kappa(c^*)$. Incentive compatibility of $c^*$ is the inequality $f - f_0 \ge \kappa\,(1 - f_0)$. For a real number $\varepsilon$:
--
--   1. **(forward direction)** If $\kappa < 1$, $0 \le \varepsilon$, $\varepsilon\,(2-\kappa) < 1-\kappa$, $f \ge 1-\varepsilon$ and $f_0 \le \varepsilon$, then the constraint holds strictly:
--   $$\kappa\,(1-f_0) < f - f_0 .$$
--   2. **(converse direction)** If $0 \le f_0 < 1$, $f \le \varepsilon \le 1$ and $\varepsilon < \kappa$, then the constraint fails:
--   $$\frac{f - f_0}{1 - f_0} < \kappa .$$
--
--   In the proof of Theorem 2, $\varepsilon = \operatorname{var}(\theta)/\eta^2 < \tau/\eta^2$, which vanishes as the prior variance bound $\tau \to 0$. When $\tfrac{1}{1+c^*} < \mu$, Chebyshev gives $P_\theta(c^*) \to 1$ and $P_\theta(0) \to 0$, so part 1 applies. When $\tfrac{1}{1+c^*} > \mu$, Chebyshev gives $P_\theta(c^*) \to 0$, so part 2 applies.
-- source:
--   Reputation in the Shadow of Exit (mission resource), Appendix, proof of Theorem 2, pp. 36-37: "Pθ(c*)→1 ... similarly Pθ(0)→0 ...; together this implies the incentive constraint holds" and "(Pθ(c*)−Pθ(0))/(1−Pθ(0)) ≤ (τ/η²−Pθ(0))/(1−Pθ(0)) ... bounded from above by κ(c*)"

import Definitions.hex_04.hex_21.Def_ReputationExit_Regime

set_option autoImplicit false

namespace ReputationExit

open MeasureTheory Set Filter Topology

theorem ic_limit_algebra {f f0 k ε : ℝ} :
    (k < 1 → 0 ≤ ε → ε * (2 - k) < 1 - k → 1 - ε ≤ f → f0 ≤ ε →
      k * (1 - f0) < f - f0) ∧
    (0 ≤ f0 → f0 < 1 → f ≤ ε → ε ≤ 1 → ε < k → (f - f0) / (1 - f0) < k) := by sorry
