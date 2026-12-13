-- Prove2me | Theorems.hex_d1.hex_ba.Thm_ThreePrimes_exists_norm_S_sub_major_le
-- name    : ThreePrimes.exists_norm_S_sub_major_le
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T17:17:27.537352+00:00
-- url     : https://prove2.me/theorems/d1bad6b2-ee38-5329-9fe1-9c233de9a20f
-- title:
--   S(N, α) on the major arcs, assuming PNT
-- statement:
--   Assume $\mathrm{PNT}$ is the statement that for every $A > 0$ there is $C$ with $|\psi(x) - x| \le Cx/(\log x)^A$ for all $x > 2$ (`PNTStatement`). For every $A > 0$ there are $C > 0$ and $N_0$ such that for $N \ge N_0$, $q \ge 1$, $(a, q) = 1$ and $\beta \in \mathbb R$, with $S(N, \alpha) = \sum_{1 \le n \le N} \Lambda(n) e(n\alpha)$ and $T(N, \beta) = \sum_{1 \le n \le N} e(n\beta)$,
--   $$\Big|S(N, a/q + \beta) - \frac{\mu(q)}{\varphi(q)}T(N, \beta)\Big| \le \varphi(q)\frac{CN}{(\log N)^A}(1 + 2\pi|\beta|N) + q\log N.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ThreePrimes/ThreePrimes/PsiBounds.lean#L139-L149

import Mathlib
import Definitions.hex_c5.hex_56.Def_TP_ThreePrimes_PsiBounds

open Finset ArithmeticFunction ElliottHalberstam Filter Asymptotics
open scoped ArithmeticFunction.Moebius
open ThreePrimes

theorem ThreePrimes.exists_norm_S_sub_major_le (hPNT : PNTStatement) {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, IsCoprime a q → ∀ β : ℝ,
      ‖S N (a / q + β) - (((μ q : ℤ) : ℂ) / q.totient) * T N β‖ ≤
        q.totient * (C * N / Real.log N ^ A * (1 + 2 * Real.pi * |β| * N)) +
          q * Real.log N := by sorry
