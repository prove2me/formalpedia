-- Prove2me | Theorems.hex_65.hex_5e.Thm_NRR_FiniteGenericPerturbation_eval_determinantPath
-- name    : NRR.FiniteGenericPerturbation.eval_determinantPath
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:32:26.127802+00:00
-- url     : https://prove2.me/theorems/655e8df7-3206-4b90-8be7-cb86f0a99940
-- title:
--   Finite Generic Perturbation: eval determinant Path
-- statement:
--   Evaluation of the determinant path is the determinant of the evaluated matrix path.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L36-L42
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L36-L42

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]

theorem NRR.FiniteGenericPerturbation.eval_determinantPath (A B : Matrix n n Real) (t : Real) :
    eval t (determinantPath A B) = Matrix.det ((1 - t) • A + t • B) := by sorry
