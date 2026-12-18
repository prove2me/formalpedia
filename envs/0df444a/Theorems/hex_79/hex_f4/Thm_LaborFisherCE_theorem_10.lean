-- Prove2me | Theorems.hex_79.hex_f4.Thm_LaborFisherCE_theorem_10
-- name    : LaborFisherCE.theorem_10
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:44:23.545494+00:00
-- url     : https://prove2.me/theorems/79f4d0e2-3379-5f95-9c90-ba05a02d98fc
-- title:
--   Theorem 10 — the competitive equilibrium prices form a convex cone in the nonnegative orthant, without zero
-- statement:
--   Let the linear labor market satisfy the standing assumptions and Assumption 1, and let $P$ be its set of competitive equilibrium prices ($p\in P$ iff some $(x,y)$ makes $(p,x,y)$ a competitive equilibrium). Then $P$ is convex. Also $\mu p\in P$ for every $p\in P$ and $\mu>0$, and every $p\in P$ satisfies $p\ge0$ and $p\ne0$.
--
--   Differences from the source:
--   - reading: the set of all CE prices is a convex cone in ℝ^k_+ (without zero) → the set is convex, closed under p ↦ μp for μ > 0, and contained in ℝ^k_+ ∖ {0}; reason: the three properties the proof establishes (PDF 25–26); no nonemptiness is asserted
--   - reading: for any input → any linear market satisfying the standing assumptions and Assumption 1; reason: the paper's standing setting (p. 9)
--   - reading: Assumption 1 not repeated in the statement → hypothesis `M.Assumption1` (and v, c ≥ 0 from Definition 1); reason: p. 9: 'we will assume that they hold throughout the paper'; without it equilibrium prices may vanish and the ratios v/p, log c are undefined
--   - reading: n users, m workers, k tasks; B_i > 0, E_j > 0, Σ B_i = Σ E_j (Section 2, pp. 8–9) → the standing hypothesis (`Standing`) with 0 < n, 0 < m, 0 < k, B_i > 0, E_j > 0, Σ B = Σ E; reason: the model's standing assumptions, stated once on pp. 8–9 and not repeated in the result; n, m, k ≥ 1 only excludes the empty market
--   - encoding: users [n], workers [m], tasks [k] → Fin n, Fin m, Fin k (0-based); vectors are functions on them; reason: Lean indexing convention; same instances
-- source:
--   Chaudhury, Kroer, Mehta, Nan and Yang, Competitive Equilibrium in Labor Economies through the Lens of Goods and Chores Fisher Markets, arXiv:2606.15060v1, Theorem 10, p. 25

import Mathlib
import Definitions.hex_97.hex_d1.Def_LaborFisherCE_Market

/-!
# Theorem 10 — the equilibrium prices form a convex cone in `ℝ^k_+` without zero

Chaudhury, Kroer, Mehta, Nan and Yang, arXiv:2606.15060v1, Theorem 10, p. 25 (Appendix A.3,
proof pp. 25–26).

**Formalization Note.**
* "The set of all competitive equilibrium prices" is `{p | ∃ x y, (p, x, y) is a CE}` of the
  linear market. "A convex cone in `ℝ^k_+` (without zero)" is stated as three clauses: the set is
  convex, closed under multiplication by every `μ > 0`, and contained in `ℝ^k_+ ∖ {0}`. The
  statement asserts no nonemptiness (that is existence, Theorem 9 / Section 4).
* "For any input": any linear market satisfying the standing assumptions and Assumption 1,
  assumed throughout the paper (p. 9).
-/

namespace LaborFisherCE

/-- **Theorem 10** (arXiv:2606.15060v1, p. 25): the set of competitive equilibrium prices of a
linear market is convex, invariant under positive scaling, and contained in `ℝ^k_+ ∖ {0}`. -/
theorem theorem_10 {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing)
    (hA : M.Assumption1) :
    Convex ℝ {p : Fin k → ℝ | M.IsCEPrice p} ∧
      (∀ p : Fin k → ℝ, M.IsCEPrice p → ∀ μ : ℝ, 0 < μ → M.IsCEPrice (μ • p)) ∧
      ∀ p : Fin k → ℝ, M.IsCEPrice p → (∀ ℓ, 0 ≤ p ℓ) ∧ p ≠ 0 := by sorry

end LaborFisherCE
