-- Prove2me | Theorems.hex_66.hex_41.Thm_ThreePrimes_pnt
-- name    : ThreePrimes.pnt
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:18:50.396943+00:00
-- url     : https://prove2.me/theorems/664157f3-194e-5184-8e2d-8287dacd6e23
-- title:
--   The prime number theorem with error term
-- statement:
--   For every $A > 0$ there is $C > 0$ such that for all real $x > 2$,
--   $$|\psi(x) - x| \le \frac{Cx}{(\log x)^A},$$
--   where $\psi(x) = \sum_{n \le x}\Lambda(n)$ is Chebyshev's function.
--
--   _Note:_ proved here from bounds on $\sum (\Lambda(n) - 1)(\log n)^k n^{-s}$ near $\operatorname{Re} s = 1$ and smoothed partial sums; the platform already has statements of this strength (e.g. `ArtinPrimitiveRoots.psi_prime_number_theorem`, and the stronger `MediumPNT`).
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/PNT.lean#L215-L267

import Mathlib
import Definitions.hex_80.hex_d5.Def_TP_ThreePrimes_PNT

open Finset
open scoped ArithmeticFunction.vonMangoldt
open ThreePrimes
open ElliottHalberstam

theorem ThreePrimes.pnt : PNTStatement := by sorry
