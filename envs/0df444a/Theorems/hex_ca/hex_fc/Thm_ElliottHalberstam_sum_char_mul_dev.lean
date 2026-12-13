-- Prove2me | Theorems.hex_ca.hex_fc.Thm_ElliottHalberstam_sum_char_mul_dev
-- name    : ElliottHalberstam.sum_char_mul_dev
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T16:51:39.165453+00:00
-- url     : https://prove2.me/theorems/cafce80d-9725-5d71-ac8c-219e61a52415
-- title:
--   Character transform of the deviation from the mean
-- statement:
--   Let $q \ge 1$, $x \in \mathbb R$ and $\chi$ a Dirichlet character mod $q$. Here $\Lambda$ is the von Mangoldt function, $\psi(x) = \sum_{n \le x} \Lambda(n)$, $\psi(x; q, a) = \sum_{n \le x,\ n \equiv a \ (q)} \Lambda(n)$ (`psiMod`), $\psi(x, \chi) = \sum_{n \le x} \chi(n)\Lambda(n)$ (`psiChar`) and $\varphi$ is Euler's totient. Then
--   $$\sum_{j \bmod q} \chi(j)\Big(\psi(x; q, j) - \frac{\psi(x)}{\varphi(q)}\Big) = \psi(x, \chi) - [\chi = \chi_0]\,\psi(x).$$
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/a48c8f23aeab9596649b05fdbb6f8873ef018bde/ElliottHalberstam/ElliottHalberstam/BarbanDavenportHalberstam.lean#L70-L84

import Mathlib
import Definitions.hex_f9.hex_ec.Def_BDH_BarbanDavenportHalberstam

open Finset ArithmeticFunction
open ElliottHalberstam
open scoped Classical

theorem ElliottHalberstam.sum_char_mul_dev {q : ℕ} [NeZero q] (x : ℝ) (χ : DirichletCharacter ℂ q) :
    ∑ j : ZMod q, χ j * ((psiMod x q j : ℂ) - (Chebyshev.psi x : ℂ) / q.totient) =
      bdhCoeff x χ := by sorry
