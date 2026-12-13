-- Prove2me | Theorems.hex_83.hex_bb.Thm_ThreePrimes_one_le_prod_one_add_sF
-- name    : ThreePrimes.one_le_prod_one_add_sF
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:15.166649+00:00
-- url     : https://prove2.me/theorems/83bb6dc7-0b4e-5936-a772-038aed83c7df
-- title:
--   The Euler product of the singular series is ≥ 1 for odd N
-- statement:
--   Let $\mathfrak s_N(q) = \mu(q)\,c_q(-N)/\varphi(q)^3$ (`sF`), where $c_q(n)$ is the Ramanujan sum, so that $\sum_q \mathfrak s_N(q)$ is the singular series of the ternary Goldbach problem. If $N$ is odd and $P \ge 2$, then $\prod_{p \le P} (1 + \mathfrak s_N(p)) \ge 1$.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/SingularSeries.lean#L342-L406

import Mathlib
import Definitions.hex_c3.hex_6c.Def_TP_ThreePrimes_SingularSeries

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.one_le_prod_one_add_sF {N : ℕ} (hN : Odd N) {P : ℕ} (hP : 2 ≤ P) :
    1 ≤ ∏ p ∈ primesLE P, (1 + sF N p) := by sorry
