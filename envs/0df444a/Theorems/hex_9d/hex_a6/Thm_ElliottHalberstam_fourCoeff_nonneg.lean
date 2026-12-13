-- Prove2me | Theorems.hex_9d.hex_a6.Thm_ElliottHalberstam_fourCoeff_nonneg
-- name    : ElliottHalberstam.fourCoeff_nonneg
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:01:32.584786+00:00
-- url     : https://prove2.me/theorems/9da64fe3-6a35-56b4-bd11-a3cf763d288c
-- title:
--   Non-negative coefficients of ζ·L(χ₁)·L(χ₂)·L(χ₁χ₂)
-- statement:
--   Let $\chi_1, \chi_2$ be Dirichlet characters with $\chi_1^2 = \chi_2^2 = 1$, and $\chi_3$ a character with $\chi_3(n) = \chi_1(n)\chi_2(n)$. Then the coefficients
--   $$a = (1 * \chi_1) * (\chi_2 * \chi_3)$$
--   (`fourCoeff`) satisfy $a(n) \ge 0$ for every $n$.
--
--   _Role:_ the positivity that drives the four-fold Estermann inequality.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelCoefficients.lean#L75-L89

import Mathlib
import Definitions.hex_77.hex_7e.Def_EH_SiegelCoefficients

open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation
open ElliottHalberstam
variable {q1 q2 q3 : ℕ}

theorem ElliottHalberstam.fourCoeff_nonneg {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2}
    {χ3 : DirichletCharacter ℂ q3} (hχ1 : χ1 ^ 2 = 1) (hχ2 : χ2 ^ 2 = 1)
    (h3 : ∀ n : ℕ, χ3 n = χ1 n * χ2 n) (n : ℕ) : 0 ≤ fourCoeff χ1 χ2 χ3 n := by sorry
