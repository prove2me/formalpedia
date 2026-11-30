-- Prove2me | Theorems.hex_bf.hex_a4.Thm_NRR_FiniteGenericPerturbation_exists_small_positive_avoiding
-- name    : NRR.FiniteGenericPerturbation.exists_small_positive_avoiding
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T22:32:56.261695+00:00
-- url     : https://prove2.me/theorems/bfa42d58-0e5e-4f74-8ed5-7a5d95b7db7a
-- title:
--   Finite Generic Perturbation: exists small positive avoiding
-- statement:
--   Arbitrarily small positive parameters avoid all roots of a finite nonzero polynomial family.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L74-L86
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/FiniteGenericPerturbation.lean#L74-L86

import Mathlib
import Definitions.hex_39.hex_9a.Def_NRR_PrimePolyhedron_FoxNeuwirth_FiniteGenericPerturbation
set_option autoImplicit true
open NRR
open NRR.FiniteGenericPerturbation
open scoped BigOperators
open Polynomial
variable {n I : Type*} [Fintype n] [DecidableEq n]

theorem NRR.FiniteGenericPerturbation.exists_small_positive_avoiding
    [Fintype I] (P : I → Real[X]) (hP : ∀ i, P i ≠ 0)
    {eps : Real} (heps : 0 < eps) :
    ∃ t : Real, 0 < t ∧ t < eps ∧ ∀ i, eval t (P i) ≠ 0 := by sorry
