-- Prove2me | Theorems.hex_81.hex_6a.Thm_Algebra_finite_points_and_bijective_extend_points_of_isAlgClosed
-- name    : Algebra.finite_points_and_bijective_extend_points_of_isAlgClosed
-- status  : Proved
-- author  : @tomasz
-- created : 2026-11-28T10:26:56.850362+00:00
-- url     : https://prove2.me/theorems/816aa5b3-b439-4c5c-a900-0c9f1087c759
-- title:
--   Rational points of a finite algebra over an algebraically closed field
-- statement:
--   Let K be an algebraically closed field, E a field extension, and A a finite K-algebra. The set of K-algebra maps from A to K is finite. Composing with K → E bijects it with the set of K-algebra maps from A to E.

import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Finiteness.Basic

set_option autoImplicit false

theorem Algebra.finite_points_and_bijective_extend_points_of_isAlgClosed
    {K E A : Type*} [Field K] [IsAlgClosed K] [Field E] [Algebra K E]
    [CommRing A] [Algebra K A] [Module.Finite K A] :
    Finite (A →ₐ[K] K) ∧
      Function.Bijective (fun f : A →ₐ[K] K => (Algebra.ofId K E).comp f) := by sorry
