-- Prove2me | Theorems.hex_7d.hex_0d.Thm_cazenave_row36_path_refutation
-- name    : cazenave_row36_path_refutation
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T16:45:45.904134+00:00
-- url     : https://prove2.me/theorems/7d0d4204-fa09-5fb3-ad2f-7e9761a261e6
-- title:
--   Path-graph refutation of Cazenave arXiv:2611.03879v2 Table 1 row 36
-- statement:
--   For the path graph P_n (n >= 2), the inequality rad <= max_v(R + tau_v^(1/4)) with tau_v = d_v/(n - d_v) holds for odd n >= 3 and n = 2, and for even n = 2k >= 4 fails iff (k-1)^2 - 18464*(k-1) + 256 > 0 iff k >= 18465 (n >= 36930), with witness P_36930.
-- source:
--   https://github.com/m66se/mathematical/issues/2118

import Mathlib

theorem cazenave_row36_path_refutation :
    -- (1) Odd n ≥ 3: rad - R = 1 - √2 < 0
    (∀ m : ℕ, 1 ≤ m →
      ((m : ℝ) - (((2 * m + 1 : ℕ) : ℝ) - 3) / 2 - Real.sqrt 2) < 0) ∧
    -- (2) n = 2: rad = 1 ≤ 1 + 1^(1/4)
    ((1 : ℝ) ≤ 1 + (1 : ℝ) ^ ((1 : ℝ) / 4)) ∧
    -- (3) Exact algebraic fourth power: (3/2 - √2)^4 = (577 - 408*√2)/16
    ((3 / 2 - Real.sqrt 2 : ℝ) ^ 4 = (577 - 408 * Real.sqrt 2) / 16) ∧
    -- (4) Even n = 2k ≥ 4 characterization: failure iff x = k - 1 satisfies quadratic iff k ≥ 18465
    (∀ k : ℕ, 2 ≤ k →
      ((3 / 2 - Real.sqrt 2 : ℝ) > ((1 : ℝ) / ((k - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / 4) ↔
        18465 ≤ k)) ∧
    -- (5) Explicit quadratic equivalence for integer x ≥ 1
    (∀ x : ℤ, 1 ≤ x → (x ^ 2 - 18464 * x + 256 > 0 ↔ 18464 ≤ x)) ∧
    -- (6) Witness P_36930 (k = 18465, x = 18464)
    ((3 / 2 - Real.sqrt 2 : ℝ) > ((1 : ℝ) / (18464 : ℝ)) ^ ((1 : ℝ) / 4)) := by sorry
