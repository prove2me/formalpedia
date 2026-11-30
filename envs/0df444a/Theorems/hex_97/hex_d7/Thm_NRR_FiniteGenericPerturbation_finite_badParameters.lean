-- Prove2me | Theorems.hex_97.hex_d7.Thm_NRR_FiniteGenericPerturbation_finite_badParameters
-- name    : NRR.FiniteGenericPerturbation.finite_badParameters
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:59:40.719872+00:00
-- url     : https://prove2.me/theorems/97d764d9-bc06-5300-ad9d-d778b63cd038
-- title:
--   Finite Generic Perturbation: finite bad Parameters
-- statement:
--   The union of the real root sets of a finite family of nonzero polynomials is finite.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L61-L71
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L61-L71

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]

theorem NRR.FiniteGenericPerturbation.finite_badParameters
    [Fintype I] (P : I → Real[X]) (hP : ∀ i, P i ≠ 0) :
    Set.Finite {t : Real | ∃ i, eval t (P i) = 0} := by sorry
