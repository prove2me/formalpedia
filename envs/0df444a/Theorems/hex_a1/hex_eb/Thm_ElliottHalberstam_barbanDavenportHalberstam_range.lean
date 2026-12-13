-- Prove2me | Theorems.hex_a1.hex_eb.Thm_ElliottHalberstam_barbanDavenportHalberstam_range
-- name    : ElliottHalberstam.barbanDavenportHalberstam_range
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:55:39.297984+00:00
-- url     : https://prove2.me/theorems/a1ebd6d6-6c9e-5d89-8156-9de5b1e16baa
-- title:
--   Barban–Davenport–Halberstam in the range Q ≥ x/(log x)^A
-- statement:
--   Here $\Lambda$ is the von Mangoldt function, $\psi(x) = \sum_{n \le x} \Lambda(n)$, $\psi(x; q, a) = \sum_{n \le x,\ n \equiv a \ (q)} \Lambda(n)$ (`psiMod`), $\psi(x, \chi) = \sum_{n \le x} \chi(n)\Lambda(n)$ (`psiChar`) and $\varphi$ is Euler's totient. Let $V(x, Q) = \sum_{q \le Q} \sum_{a \bmod q,\ (a, q) = 1} \big(\psi(x; q, a) - \psi(x)/\varphi(q)\big)^2$ (`varianceBDH`) and $A > 0$. There is $C > 0$ such that for all real $x > 2$ and natural $Q$ with $x/(\log x)^A \le Q \le x$,
--   $$V(x, Q) \le C\,xQ\log x.$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L612-L628

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.barbanDavenportHalberstam_range {A : ℝ} (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x : ℝ, 2 < x → ∀ Q : ℕ, x / Real.log x ^ A ≤ Q → (Q : ℝ) ≤ x →
      varianceBDH x Q ≤ C * (x * Q * Real.log x) := by sorry
