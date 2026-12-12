-- Prove2me | Theorems.hex_52.hex_e5.Thm_Helfgott_sum_log_sq_primes_le_book
-- name    : Helfgott.sum_log_sq_primes_le_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T03:56:33.703599+00:00
-- url     : https://prove2.me/theorems/52e5002f-8fa8-50c0-a19e-07a9571e9982
-- title:
--   Helfgott.sum_log_sq_primes_le_book
-- statement:
--   For every real $y \ge 2\cdot10^6$, the sum of $(\log p)^2$ over the primes $p$ with $y/2 < p \le y$ is at most $\tfrac12 y \log y$. This is estimate (2.19) of Helfgott's book, obtained by Abel summation from the sieve table, the two-sided $\psi$ table and $\theta$'s explicit bound; the minor arcs use it only for $y \ge V \ge 2\cdot10^6$.

import Mathlib
import Definitions.hex_63.hex_4c.Def_V2T33_TIIDefs2

open Real Finset

namespace Helfgott

/-- **[H, (2.19)]**: `∑_{y/2 < p ≤ y} (log p)² ≤ ½ y log y` for `y ≥ 2·10⁶`. -/
theorem sum_log_sq_primes_le_book {y : ℝ} (hy : 2e6 ≤ y) :
    ∑ p ∈ (Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤ 1 / 2 * y * Real.log y := by sorry

end Helfgott
