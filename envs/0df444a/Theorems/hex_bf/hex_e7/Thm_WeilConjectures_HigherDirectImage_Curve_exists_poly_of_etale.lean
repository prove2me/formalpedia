-- Prove2me | Theorems.hex_bf.hex_e7.Thm_WeilConjectures_HigherDirectImage_Curve_exists_poly_of_etale
-- name    : WeilConjectures.HigherDirectImage.Curve.exists_poly_of_etale
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:59:53.387287+00:00
-- url     : https://prove2.me/theorems/bfe7355f-1a6e-5e68-89a6-0705e51e8288
-- title:
--   Values of an étale algebra in a field are algebraic over the base
-- statement:
--   Let $R$ be an étale $A$-algebra, $\psi:R\to K$ a ring map to a field and $r\in R$. There is $q\in A[X]$ whose image under $A\to R\to K$ is nonzero and has $\psi(r)$ as a root.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 151.5 (tag 00UW), p. 406. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
set_option backward.isDefEq.respectTransparency.types false
variable {A R K L : Type} [CommRing A] [CommRing R] [Field K] [Field L]

theorem WeilConjectures.HigherDirectImage.Curve.exists_poly_of_etale [Algebra A R] [Algebra.Etale A R] (ψ : R →+* K) (r : R) :
    ∃ q : A[X], q.map (ψ.comp (algebraMap A R)) ≠ 0 ∧
      (q.map (ψ.comp (algebraMap A R))).eval (ψ r) = 0 := by sorry
