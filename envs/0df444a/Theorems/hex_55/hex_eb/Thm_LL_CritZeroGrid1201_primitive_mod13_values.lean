-- Prove2me | Theorems.hex_55.hex_eb.Thm_LL_CritZeroGrid1201_primitive_mod13_values
-- name    : LL_CritZeroGrid1201.primitive_mod13_values
-- status  : Proved
-- author  : @dErrelict
-- created : 2026-12-03T00:44:09.590168+00:00
-- url     : https://prove2.me/theorems/55eb8482-7d7c-5b55-9db3-53f94c2d1a8c
-- title:
--   Enumeration of the primitive character values modulo 13
-- statement:
--   For a primitive character modulo 13, the values on powers of the generator 2 are the corresponding powers of a nontrivial twelfth root of unity. The exponent of that root is one of 1 through 11.
-- source:
--   Character enumeration for https://prove2.me/theorems/dcdafa87-6b2a-50e2-a12d-4b6f18ade464

import Mathlib

open Complex

namespace LL_CritZeroGrid1201

theorem primitive_mod13_values (χ : DirichletCharacter ℂ 13) (hχ : χ.IsPrimitive) :
    ∃ m : ℕ, 0 < m ∧ m < 12 ∧ ∀ j : ℕ,
      χ ((2 : ZMod 13) ^ j) = Complex.exp (2 * (Real.pi : ℂ) * Complex.I / 12) ^ (m * j) := by sorry

end LL_CritZeroGrid1201
