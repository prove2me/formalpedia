-- Prove2me | Theorems.hex_ba.hex_be.Thm_ThreePrimes_exists_psiMod_uniform
-- name    : ThreePrimes.exists_psiMod_uniform
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:14.17638+00:00
-- url     : https://prove2.me/theorems/babe577a-e4f7-5d7c-bb91-d195aa15bab2
-- title:
--   PNT in progressions, uniform up to N
-- statement:
--   Assume $\mathrm{PNT}$ is the statement that for every $A > 0$ there is $C$ with $|\psi(x) - x| \le Cx/(\log x)^A$ for all $x > 2$ (`PNTStatement`). For every $A > 0$ there are $C > 0$ and $N_0$ such that for $N \ge N_0$, $q \ge 1$, $(b, q) = 1$ and $m \le N$,
--   $$\Big|\psi(m; q, b) - \frac{m}{\varphi(q)}\Big| \le \frac{CN}{(\log N)^A}.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/PsiBounds.lean#L68-L137

import Mathlib
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds

open Finset ArithmeticFunction ElliottHalberstam Filter Asymptotics
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.exists_psiMod_uniform (hPNT : PNTStatement) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q → ∀ b : ℕ, Nat.Coprime b q →
      ∀ m ≤ N, |psiMod m q b - m / q.totient| ≤ C * N / Real.log N ^ A := by sorry
