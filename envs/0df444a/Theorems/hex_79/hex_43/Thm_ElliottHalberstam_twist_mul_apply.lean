-- Prove2me | Theorems.hex_79.hex_43.Thm_ElliottHalberstam_twist_mul_apply
-- name    : ElliottHalberstam.twist_mul_apply
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:01:10.01101+00:00
-- url     : https://prove2.me/theorems/7943697b-699f-5998-91d2-91929d67e17f
-- title:
--   A Dirichlet convolution identity for characters
-- statement:
--   Let $\chi_1, \chi_2, \chi_3$ be Dirichlet characters with $\chi_3(n) = \chi_1(n)\chi_2(n)$ for all $n$. Then for all $n$,
--   $$(\chi_2 * \chi_3)(n) = \chi_2(n)\,(1 * \chi_1)(n),$$
--   where $*$ is Dirichlet convolution.
--
--   _Role:_ a step in showing that the coefficients of $\zeta L(\chi_1)L(\chi_2)L(\chi_1\chi_2)$ are non-negative.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/SiegelCoefficients.lean#L36-L47

import Mathlib
import Definitions.hex_77.hex_7e.Def_EH_SiegelCoefficients

open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation
open ElliottHalberstam
variable {q1 q2 q3 : ℕ}

theorem ElliottHalberstam.twist_mul_apply {χ1 : DirichletCharacter ℂ q1} {χ2 : DirichletCharacter ℂ q2}
    {χ3 : DirichletCharacter ℂ q3} (h3 : ∀ n : ℕ, χ3 n = χ1 n * χ2 n) (n : ℕ) :
    (toArithmeticFunction (χ2 ·) * toArithmeticFunction (χ3 ·)) n = χ2 n * zetaMul χ1 n := by sorry
