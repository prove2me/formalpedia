-- Prove2me | Theorems.hex_d5.hex_90.Thm_ElliottHalberstam_sum_units_sq_eq
-- name    : ElliottHalberstam.sum_units_sq_eq
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:51:58.252121+00:00
-- url     : https://prove2.me/theorems/d590ba82-4855-5bf4-85fc-dbcef69f5519
-- title:
--   Parseval for the deviations mod q
-- statement:
--   Let $q \ge 1$ and $x \in \mathbb R$. Here $\Lambda$ is the von Mangoldt function, $\psi(x) = \sum_{n \le x} \Lambda(n)$, $\psi(x; q, a) = \sum_{n \le x,\ n \equiv a \ (q)} \Lambda(n)$ (`psiMod`), $\psi(x, \chi) = \sum_{n \le x} \chi(n)\Lambda(n)$ (`psiChar`) and $\varphi$ is Euler's totient. With $c_\chi = \psi(x, \chi) - [\chi = \chi_0]\psi(x)$,
--   $$\varphi(q) \sum_{a \bmod q,\ (a, q) = 1} \Big(\psi(x; q, a) - \frac{\psi(x)}{\varphi(q)}\Big)^2 = \sum_{\chi \bmod q} |c_\chi|^2.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L86-L99

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_units_sq_eq {q : ℕ} [NeZero q] (x : ℝ) :
    (q.totient : ℝ) * ∑ a ∈ range q with Nat.Coprime a q,
        (psiMod x q a - Chebyshev.psi x / (q.totient : ℝ)) ^ 2 =
      ∑ χ : DirichletCharacter ℂ q, ‖bdhCoeff x χ‖ ^ 2 := by sorry
