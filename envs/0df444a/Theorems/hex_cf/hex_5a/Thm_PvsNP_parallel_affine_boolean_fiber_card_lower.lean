-- Prove2me | Theorems.hex_cf.hex_5a.Thm_PvsNP_parallel_affine_boolean_fiber_card_lower
-- name    : PvsNP.parallel_affine_boolean_fiber_card_lower
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T06:41:48.672594+00:00
-- url     : https://prove2.me/theorems/cf5a0f6a-3f20-5743-bb31-49598937f20e
-- title:
--   Parallel Boolean sketch fibers have size at least the exponential degree deficit
-- statement:
--   Suppose all coordinates of a polynomial sketch are constant on one binary affine parameter space. On any parallel parameter space of dimension m, every fiber of the sketch has at least 2^(m−D) parameter assignments, where D bounds the sum over the coordinates of one less than each positive degree bound. No injectivity of the parametrization is needed to count assignments.
-- source:
--   Combines affine degree drop and the binary Reed–Muller support bound for exact polynomial sketch fibers.

import Mathlib

set_option autoImplicit false

open MvPolynomial
open scoped BigOperators

theorem PvsNP.parallel_affine_boolean_fiber_card_lower {I J Check : Type}
    [Fintype J] [DecidableEq J] [Fintype Check]
    (coordinate : Check → MvPolynomial I (ZMod 2))
    (forms : I → MvPolynomial J (ZMod 2))
    (reference target : I → ZMod 2) (base : Finset J)
    (bound : Check → ℕ) (degree : ℕ)
    (formsDegree : ∀ i, (forms i).totalDegree ≤ 1)
    (coordinateDegree : ∀ check, (coordinate check).totalDegree ≤ bound check + 1)
    (budget : (∑ check, bound check) ≤ degree)
    (constant : Check → ZMod 2)
    (constancy : ∀ check (point : J → ZMod 2),
      eval (fun i => eval point (forms i) + reference i) (coordinate check) = constant check) :
    2 ^ (Fintype.card J - degree) ≤ (Finset.univ.filter fun point : Finset J => ∀ check,
      eval (fun i => eval (fun j => if j ∈ point then 1 else 0) (forms i) + target i) (coordinate check) =
        eval (fun i => eval (fun j => if j ∈ base then 1 else 0) (forms i) + target i) (coordinate check)).card := by sorry
