-- Prove2me | Theorems.hex_93.hex_3b.Thm_ElliottHalberstam_barbanDavenportHalberstam
-- name    : ElliottHalberstam.barbanDavenportHalberstam
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:55:26.834559+00:00
-- url     : https://prove2.me/theorems/933b67ee-8ca2-54ed-8b53-82df6d846e39
-- title:
--   The Barban–Davenport–Halberstam theorem
-- statement:
--   Here $\Lambda$ is the von Mangoldt function, $\psi(x) = \sum_{n \le x} \Lambda(n)$, $\psi(x; q, a) = \sum_{n \le x,\ n \equiv a \ (q)} \Lambda(n)$ (`psiMod`), $\psi(x, \chi) = \sum_{n \le x} \chi(n)\Lambda(n)$ (`psiChar`) and $\varphi$ is Euler's totient. Let $V(x, Q) = \sum_{q \le Q} \sum_{a \bmod q,\ (a, q) = 1} \big(\psi(x; q, a) - \psi(x)/\varphi(q)\big)^2$ (`varianceBDH`). For every $A > 0$ there is $C > 0$ such that for all real $x > 2$ and natural $Q \le x$,
--   $$V(x, Q) \le C\Big(xQ\log x + \frac{x^2}{(\log x)^A}\Big).$$
--
--   _Reference:_ Barban (1964), Davenport–Halberstam (1966); see Davenport, *Multiplicative Number Theory*, ch. 29. Unconditional; the proof uses the large sieve and the Siegel–Walfisz theorem.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L480-L610

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.barbanDavenportHalberstam : BarbanDavenportHalberstamStatement := by sorry
