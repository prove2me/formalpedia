-- Prove2me | Theorems.hex_55.hex_9b.Thm_BackreferenceMatching_theorem_5
-- name    : BackreferenceMatching.theorem_5
-- status  : Proved
-- author  : @Soh Kumabe
-- created : 2026-12-01T16:15:21.204646+00:00
-- url     : https://prove2.me/theorems/559be5d9-8093-5549-92f6-20482c328f3a
-- title:
--   Theorem 5. The exponent lower bound for a fixed expression with $k$ variables
-- statement:
--   For every fixed $k\ge1$, assume the orthogonal-vectors hypothesis for $2k$ sets. There is a fixed expression with $k$ variables and unboundedly many possible reads for which no deterministic word RAM decides matching in $O(n^{2k-\varepsilon})$ time, for any $\varepsilon>0$. The expression can depend on $k$ and is fixed before the choice of $\varepsilon$.
-- source:
--   Soh Kumabe and Yuya Uezato, On the Complexity of the Matching Problem of Regular Expressions with Backreferences, arXiv:2605.07289, Theorem 5 (§3.3). https://arxiv.org/html/2605.07289v1#Thmtheorem5

import Definitions.hex_67.hex_d4.Def_BackreferenceMatching_Hardness

namespace BackreferenceMatching

theorem theorem_5 (k : ℕ) (hk : 1 ≤ k) (h : OVHypothesis (2 * k)) :
    ∃ (q : ℕ) (e : Expr q), e.variableCount = k ∧ UnboundedUse e ∧
      ∀ ε : ℝ, 0 < ε → ¬ FixedAlgorithm e (2 * (k : ℝ) - ε) := by
  sorry

end BackreferenceMatching
