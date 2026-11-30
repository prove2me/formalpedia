-- Prove2me | Theorems.hex_49.hex_f4.Thm_PeterfalviProblem_exists_frobenius_cyclic_vector
-- name    : PeterfalviProblem.exists_frobenius_cyclic_vector
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:32:59.038085+00:00
-- url     : https://prove2.me/theorems/49f4a65d-f7d3-451f-9ebf-18825c78c572
-- title:
--   Peterfalvi Problem: exists frobenius cyclic vector
-- statement:
--   The module is cyclic. There is an element `θ` whose annihilator is exactly the ideal
--   `(X^q - 1)`, and every element is a polynomial multiple of `θ`.
--
--   Source: https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L77-L148
-- source:
--   https://github.com/yawara/peterfalvi-problem/blob/698b7ae0af649f7fad48c482aa8ff0d2d14336bb/PeterfalviProblem/Algebra/FrobeniusCyclicModule.lean#L77-L148

import Mathlib.Algebra.Module.PID
import Mathlib.Algebra.Polynomial.Module.AEval
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.AnnihilatingPolynomial
import Definitions.hex_08.hex_06.Def_PeterfalviProblem_Algebra_FrobeniusCyclicModule
set_option autoImplicit false
open PeterfalviProblem
open Polynomial
variable (p q : ℕ) [Fact p.Prime]

theorem PeterfalviProblem.exists_frobenius_cyclic_vector (hq0 : q ≠ 0) :
    ∃ θ : GaloisField p q,
      (∀ c : (ZMod p)[X],
        aeval (frobEnd p q) c θ = 0 ↔ (X ^ q - 1 : (ZMod p)[X]) ∣ c) ∧
      ∀ y : GaloisField p q, ∃ c : (ZMod p)[X], aeval (frobEnd p q) c θ = y := by sorry
