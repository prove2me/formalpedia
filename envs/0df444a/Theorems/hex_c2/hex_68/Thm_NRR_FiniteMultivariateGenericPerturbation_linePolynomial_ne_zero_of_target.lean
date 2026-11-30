-- Prove2me | Theorems.hex_c2.hex_68.Thm_NRR_FiniteMultivariateGenericPerturbation_linePolynomial_ne_zero_of_target
-- name    : NRR.FiniteMultivariateGenericPerturbation.linePolynomial_ne_zero_of_target
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:01:22.723483+00:00
-- url     : https://prove2.me/theorems/c26875d2-af13-49eb-8f97-8e0d83c76cd6
-- title:
--   Finite Multivariate Generic Perturbation: line Polynomial ne zero of target
-- statement:
--   A target nonvanishing evaluation makes the corresponding line polynomial nonzero.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteMultivariateGenericPerturbation.lean#L91-L98
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteMultivariateGenericPerturbation.lean#L91-L98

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

theorem NRR.FiniteMultivariateGenericPerturbation.linePolynomial_ne_zero_of_target
    (a b : J → Real) (P : MvPolynomial J Real)
    (hb : MvPolynomial.eval b P ≠ 0) :
    linePolynomial a b P ≠ 0 := by sorry
