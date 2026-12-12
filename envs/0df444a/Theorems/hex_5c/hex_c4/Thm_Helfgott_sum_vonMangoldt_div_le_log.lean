-- Prove2me | Theorems.hex_5c.hex_c4.Thm_Helfgott_sum_vonMangoldt_div_le_log
-- name    : Helfgott.sum_vonMangoldt_div_le_log
-- status  : Proved
-- author  : @Barry_Wu
-- created : 2026-12-11T12:40:39.627203+00:00
-- url     : https://prove2.me/theorems/5cc4728d-5534-5583-9028-cf06e6fd2da5
-- title:
--   [H,(2.12)] sum_{n<=x} Lambda(n)/n <= log x for x >= 1
-- statement:
--   ## The Mertens/Rosser-Schoenfeld bound for $\sum_{n\le x}\Lambda(n)/n$
--
--   For every real $x\ge 1$,
--   $$\sum_{n\le x}\frac{\Lambda(n)}{n}\ \le\ \log x .$$
--
--   This is [H, (2.12)], quoted from Rosser-Schoenfeld (1962), (3.23). In the repository it is proved from Chebyshev's identity $\sum_{n\le N}\Lambda(n)\lfloor N/n\rfloor=\log N!$ by summation by parts, together with the explicit bound $\psi(y)<1.03883\,y$; the latter rests on the kernel-checked prime-sieve tables and on the analytic $\psi$ estimates obtained from Platt's GRH verification, whose `RSBounds` package is unavailable here. It is used in [H, (6.9)] to bound $\sum_{v\le N}\Lambda(v)(q,v)/v$.

import Mathlib

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace Helfgott

theorem sum_vonMangoldt_div_le_log (x : ℝ) (hx : 1 ≤ x) :
    ∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) / n ≤ Real.log x := by sorry

end Helfgott
