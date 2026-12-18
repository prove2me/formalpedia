-- Prove2me | Theorems.hex_8d.hex_67.Thm_Helfgott_logsq_large_book
-- name    : Helfgott.logsq_large_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-12T07:50:18.334504+00:00
-- url     : https://prove2.me/theorems/8d67a755-6258-5fa1-b9e1-b9102639c373
-- title:
--   Helfgott.logsq_large_book
-- statement:
--   For every real y ≥ 5·10⁷, the sum of (log p)² over primes in (y/2, y] is at most ½ y log y (Helfgott (2.19) on the large range; via Abel summation from the explicit bound |θ(n) − n| ≤ n/log³n + ε_pl n on [10¹², ∞), and Rosser–Schoenfeld-type explicit ψ bounds below).

import Mathlib

open Finset

namespace Helfgott

theorem logsq_large_book (y : ℝ) (hy : 50000000 ≤ y) :
    ∑ p ∈ (Ioc ⌊y / 2⌋₊ ⌊y⌋₊).filter Nat.Prime, Real.log p ^ 2 ≤
      1 / 2 * y * Real.log y := by sorry

end Helfgott
