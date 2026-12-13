-- Prove2me | Theorems.hex_c2.hex_6c.Thm_Helfgott_ramareMoebius_large_book
-- name    : Helfgott.ramareMoebius_large_book
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-13T05:57:20.922906+00:00
-- url     : https://prove2.me/theorems/c26cdbb7-a5c1-505b-b5b7-0a87907721d2
-- title:
--   Ramaré–Möbius bound beyond 6·10^5 from Mertens and psi estimates
-- statement:
--   For every real x with 600000 ≤ x, |sum_{n ≤ x} mu(n)/n| ≤ 0.03 / log x. This is the analytic half of Helfgott's note mobius003.tex: Mertens' bound |M(n)| ≤ 0.571 sqrt(n) together with the explicit Chebyshev psi estimate under the verified finite Riemann hypothesis, summed by partial summation.
-- source:
--   https://github.com/Garald1/RSBounds (note mobius003.tex, MoebiusInputs / Schoenfeld1976 targets)

import Mathlib

open Finset
open scoped ArithmeticFunction.Moebius

namespace Helfgott

theorem ramareMoebius_large_book (x : ℝ) (hx : 11815 ≤ x) (h2 : 600000 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by sorry

end Helfgott
