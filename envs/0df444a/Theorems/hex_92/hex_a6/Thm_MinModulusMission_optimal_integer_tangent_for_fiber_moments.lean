-- Prove2me | Theorems.hex_92.hex_a6.Thm_MinModulusMission_optimal_integer_tangent_for_fiber_moments
-- name    : MinModulusMission.optimal_integer_tangent_for_fiber_moments
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-21T13:43:57.940917+00:00
-- url     : https://prove2.me/theorems/92a64f90-d971-4518-8dbb-2c8aa4b603e6
-- title:
--   Optimal integer parameter for a fiber second-moment bound
-- statement:
--   Let $R>0$ and $P\ge0$ be integers. For each positive integer $t$, define the fiber-moment lower bound
--   $$b_t=\frac{tR-P}{\binom{t+1}{2}}.$$
--   Then $u=\lfloor2P/R\rfloor+1$ maximizes $b_t$ over all positive integers $t$.
--
--   Here $R$ may be the number of surviving sources in a finite map and $P$ the number of unordered source pairs in the same fiber. In that setting every $b_t$ is a lower bound on the number of image values. The result chooses the strongest bound in this family without a parameter search. When $2P/R$ is a positive integer, the two adjacent parameters tie and this formula selects the larger one.
--
--   This is an arithmetic optimization lemma. It gives no upper bound on collision or landing costs and does not prove the min-modulus mission or its odd complementary budget.

import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

theorem MinModulusMission.optimal_integer_tangent_for_fiber_moments (R P t : ℕ) (hR : 0 < R) (ht : 1 ≤ t) :
    2 * ((t : ℚ) * R - P) / ((t : ℚ) * ((t : ℚ) + 1)) ≤
      2 * (((2*P/R+1 : ℕ) : ℚ) * R - P) /
        (((2*P/R+1 : ℕ) : ℚ) * (((2*P/R+1 : ℕ) : ℚ) + 1)) := by sorry
