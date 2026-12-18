-- Prove2me | Theorems.hex_a6.hex_3b.Thm_PriorAgnosticAgg_known_unknown_separation
-- name    : PriorAgnosticAgg.known_unknown_separation
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:30:07.301845+00:00
-- url     : https://prove2.me/theorems/a63b746a-4b20-5148-a526-66f405abb8e4
-- title:
--   $\frac{5\sqrt5-11}{8}<0.0226<\frac{31}{1326}$ and the $6\times10^{-5}$ optimality gap
-- statement:
--   This records the numerical comparisons the paper draws between its bounds.
--
--   1. **Strict separation (Section 1.1).** The known-state lower bound of Arieli et al. (2018) and the regret $0.0226$ attainable when $\Theta=\{0,1\}$ is known both lie strictly below the unknown-state lower bound of Theorem 3.4:
--   $$\frac{5\sqrt5-11}{8}<0.0226<\frac{31}{1326}.$$
--   2. **Optimality gap of $f_{0.5168}$ (Section 3.3).** In the known-$\{0,1\}$ setting, the bound $0.022599$ of Proposition 3.5 exceeds the lower bound $\frac{5\sqrt5-11}{8}\approx0.0225425$ by about $6\times10^{-5}$:
--   $$5\times10^{-5}<0.022599-\frac{5\sqrt5-11}{8}<6\times10^{-5}.$$
--
--   Together with Theorem 3.4 and Proposition 3.5, item 1 shows that robust aggregation with conditionally independent signals is strictly harder when the state space is unknown.
-- source:
--   arXiv:2604.24517v2, Section 1.1 (p. 3, '0.0226, which is strictly below 0.0234') and Section 3.3 (p. 15, optimality gap ≈ 6×10^{-5})

import Mathlib

namespace PriorAgnosticAgg
theorem known_unknown_separation :
    (5 * Real.sqrt 5 - 11) / 8 < 0.0226 ∧ (0.0226 : ℝ) < 31 / 1326 ∧
    5e-5 < 0.022599 - (5 * Real.sqrt 5 - 11) / 8 ∧ 0.022599 - (5 * Real.sqrt 5 - 11) / 8 < 6e-5 := by sorry
end PriorAgnosticAgg
