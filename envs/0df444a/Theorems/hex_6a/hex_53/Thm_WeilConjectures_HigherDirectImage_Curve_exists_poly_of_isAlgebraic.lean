-- Prove2me | Theorems.hex_6a.hex_53.Thm_WeilConjectures_HigherDirectImage_Curve_exists_poly_of_isAlgebraic
-- name    : WeilConjectures.HigherDirectImage.Curve.exists_poly_of_isAlgebraic
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:59:54.611304+00:00
-- url     : https://prove2.me/theorems/6a53b112-0d80-5025-92b4-8df7804c542d
-- title:
--   Transitivity of algebraicity over the image of a ring
-- statement:
--   Let $f:A\to K$ with every element of $K$ a root of a nonzero polynomial in $f(A)[X]$, and $L/K$ algebraic. Then every element of $L$ is a root of a nonzero polynomial with coefficients in the image of $A$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
set_option backward.isDefEq.respectTransparency.types false
variable {A R K L : Type} [CommRing A] [CommRing R] [Field K] [Field L]

theorem WeilConjectures.HigherDirectImage.Curve.exists_poly_of_isAlgebraic [Algebra K L] [Algebra.IsAlgebraic K L] (f : A →+* K)
    (hf : ∀ y : K, ∃ q : A[X], q.map f ≠ 0 ∧ (q.map f).eval y = 0) (x : L) :
    ∃ q : A[X], q.map ((algebraMap K L).comp f) ≠ 0 ∧
      (q.map ((algebraMap K L).comp f)).eval x = 0 := by sorry
