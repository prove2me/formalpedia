-- Prove2me | Theorems.hex_cf.hex_39.Thm_LefebvreLemmas_alg_cyclotomic_three_dvd_sum
-- name    : LefebvreLemmas.alg_cyclotomic_three_dvd_sum
-- status  : Proved
-- author  : @Secousses
-- created : 2026-12-04T07:33:05.406524+00:00
-- url     : https://prove2.me/theorems/cf39d35a-f3b5-58eb-923c-fe413ae30c32
-- title:
--   Cyclotomic three dvd sum
-- statement:
--   Over any commutative ring, for all $a, b, c \in \mathbb{N}$,
--   $x^2 + x + 1 \mid x^{3a} + x^{3b+1} + x^{3c+2}$. (Since $x^2 + x + 1 \mid x^3 - 1$, each $x^{3m} \equiv 1$.)
--
--   **Attribution.** *Lefebvre's lemmas*, a series of short reusable lemmas formalised in Lean 4.
-- source:
--   Folklore (classical olympiad exercise on polynomial divisibility).

import Mathlib

set_option autoImplicit false

namespace LefebvreLemmas
theorem alg_cyclotomic_three_dvd_sum {R : Type*} [CommRing R] (a b c : ℕ) :
    (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial R) ∣
      Polynomial.X ^ (3 * a) + Polynomial.X ^ (3 * b + 1) + Polynomial.X ^ (3 * c + 2) := by sorry
end LefebvreLemmas
