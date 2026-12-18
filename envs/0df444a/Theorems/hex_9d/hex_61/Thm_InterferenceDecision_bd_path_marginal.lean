-- Prove2me | Theorems.hex_9d.hex_61.Thm_InterferenceDecision_bd_path_marginal
-- name    : InterferenceDecision.bd_path_marginal
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T07:18:37.420283+00:00
-- url     : https://prove2.me/theorems/9d614854-b944-59b5-b5fe-29d87e1fec17
-- title:
--   Path law of the experiment: normalization and E[Y_i | Z]
-- statement:
--   Let the platform satisfy the standing assumptions, let $\nu_1$ be a probability vector (the law of the state seen by the first customer) and let $Z\in\{0,1\}^N$ be a deterministic assignment. Under the law of the states $X_i$ and bookings $Y_i$ given by (48)-(50), the path weights sum to one, and for every customer $i$
--
--   $$\mathbb E[Y_i\mid Z]=\sum_k \nu^Z_i(k)\,p_{Z_i}(k),$$
--
--   where $\nu^Z_i$ is the state distribution seen by customer $i$ (the recursion (22)). This is equation (51) of the paper.
--
--   **Formalization Note** Customers are indexed from $0$; `lawSeen ν₁ (extendAssign Z) i` is the law seen by the customer with index $i$.
-- source:
--   Johari, Li, Murthy, Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, https://arxiv.org/abs/2410.06580v4, Appendix B.3 (48)-(50) and equation (51) in the proof of Theorem 5.1 (p. 65)

import Mathlib
import Definitions.hex_3c.hex_94.Def_InterferenceDecision_Platform

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped NNReal

namespace InterferenceDecision

/-- Path-law marginals (48)-(50): for a deterministic assignment `Z`, the path weights sum to `1`, and
`E[Y_i | Z] = ∑_k ν^Z_i(k) p_{Z_i}(k)` (51), where `ν^Z_i` is the law seen by customer `i`. -/
theorem bd_path_marginal {K : ℕ} (P : Platform K) (hP : P.Valid) (ν₁ : Fin (K + 1) → ℝ)
    (hν : IsProbVec ν₁) {N : ℕ} (Z : Fin N → Bool) :
    ∑ x, ∑ y, P.pathWeight ν₁ Z x y = 1 ∧
      ∀ i : Fin N, ∑ x, ∑ y, P.pathWeight ν₁ Z x y * zr (y i) =
        ∑ k, P.lawSeen ν₁ (extendAssign Z) i k * P.p (Z i) k := by sorry

end InterferenceDecision
