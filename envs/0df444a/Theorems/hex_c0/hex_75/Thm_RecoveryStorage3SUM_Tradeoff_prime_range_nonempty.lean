-- Prove2me | Theorems.hex_c0.hex_75.Thm_RecoveryStorage3SUM_Tradeoff_prime_range_nonempty
-- name    : RecoveryStorage3SUM.Tradeoff.prime_range_nonempty
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:03:07.646822+00:00
-- url     : https://prove2.me/theorems/c07588f0-e584-5deb-a1d2-aefc0c035f05
-- title:
--   Section 3: $[X,2X)$ contains a prime for $X>1$
-- statement:
--   The prime sampling range is nonempty, Section 3, p.6.
--
--   For every real number $X>1$ there is a prime $p$ with
--
--   $$X\le p<2X.$$
--
--   Each run $j$ of the data structure draws a uniformly random prime $p_j\in[n^{2-\delta}\log^3 n,\ 2n^{2-\delta}\log^3 n)$. Taking $X=n^{2-\delta}\log^3 n$, which exceeds $1$ for large $n$, shows that this range contains a prime, so the uniform draw is well defined. The statement is a real-interval form of Bertrand's postulate.
-- source:
--   Recovery Beats Storage: Improved Space for Preprocessed 3SUM, Section 3 ('run j draws its own uniformly random prime p_j in [n^{2-delta} log^3 n, 2 n^{2-delta} log^3 n)'), p.6

import Mathlib

namespace RecoveryStorage3SUM.Tradeoff

/-- Section 3, p.6: each run draws a uniformly random prime `p ∈ [X, 2X)` with
`X = n^{2-δ} log³ n`; this range always contains a prime when `X > 1` (Bertrand's postulate), so
the sampling step is well defined. -/
theorem prime_range_nonempty (X : ℝ) (hX : 1 < X) :
    ∃ p : ℕ, p.Prime ∧ X ≤ p ∧ (p : ℝ) < 2 * X := by sorry

end RecoveryStorage3SUM.Tradeoff
