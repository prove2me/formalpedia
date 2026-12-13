-- Prove2me | Theorems.hex_d1.hex_3c.Thm_ThreePrimes_abs_psiMod_sub_le
-- name    : ThreePrimes.abs_psiMod_sub_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:24.313222+00:00
-- url     : https://prove2.me/theorems/d13c45d9-b414-583f-9f47-f2ded0fada96
-- title:
--   PNT in progressions with error (log x)^(−A), uniformly in q
-- statement:
--   Assume $\mathrm{PNT}$ is the statement that for every $A > 0$ there is $C$ with $|\psi(x) - x| \le Cx/(\log x)^A$ for all $x > 2$ (`PNTStatement`). Then for every $A > 0$ there is $C > 0$ with
--   $$\Big|\psi(x; q, b) - \frac{x}{\varphi(q)}\Big| \le \frac{Cx}{(\log x)^A}$$
--   for all $x > 2$, $q \ge 1$ and $b$ coprime to $q$.
--
--   _Role:_ combines PNT with the Siegel–Walfisz theorem; for large $q$ the bound is trivial.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/PsiBounds.lean#L42-L66

import Mathlib
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds

open Finset ArithmeticFunction ElliottHalberstam Filter Asymptotics
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.abs_psiMod_sub_le (hPNT : PNTStatement) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ q : ℕ, 1 ≤ q → ∀ b : ℕ, Nat.Coprime b q →
      |psiMod x q b - x / q.totient| ≤ C * x / Real.log x ^ A := by sorry
