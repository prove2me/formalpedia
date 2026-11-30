-- Prove2me | Theorems.hex_91.hex_5f.Thm_NRR_FiniteMultivariateGenericPerturbation_exists_eval_ne_zero
-- name    : NRR.FiniteMultivariateGenericPerturbation.exists_eval_ne_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:59:59.023541+00:00
-- url     : https://prove2.me/theorems/915f0c7e-5308-4d07-8e08-5a79e2aa47e1
-- title:
--   Finite Multivariate Generic Perturbation: exists eval ne zero
-- statement:
--   A nonzero real multivariate polynomial has a nonzero evaluation.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteMultivariateGenericPerturbation.lean#L29-L37
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteMultivariateGenericPerturbation.lean#L29-L37

import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.Polynomial
import Definitions.hex_08.hex_d8.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteMultivariateGenericPerturbation
set_option autoImplicit true
open NRR
open NRR.FiniteMultivariateGenericPerturbation
open scoped BigOperators
open Polynomial MvPolynomial
variable {J I : Type*} [Fintype I]

theorem NRR.FiniteMultivariateGenericPerturbation.exists_eval_ne_zero (P : MvPolynomial J Real) (hP : P ≠ 0) :
    ∃ b : J → Real, MvPolynomial.eval b P ≠ 0 := by sorry
