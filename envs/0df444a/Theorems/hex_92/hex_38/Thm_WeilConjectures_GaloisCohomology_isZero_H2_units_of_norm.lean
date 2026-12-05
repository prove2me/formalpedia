-- Prove2me | Theorems.hex_92.hex_38.Thm_WeilConjectures_GaloisCohomology_isZero_H2_units_of_norm
-- name    : WeilConjectures.GaloisCohomology.isZero_H2_units_of_norm
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:30.459436+00:00
-- url     : https://prove2.me/theorems/92382870-d375-52f3-9f4c-0ce6bce649bb
-- title:
--   For a cyclic extension with surjective norm, H^2 of the units vanishes
-- statement:
--   Let $E/F$ be a finite cyclic Galois extension such that every $a\in F^\times$ is a norm $N_{E/F}(b)$ with $b\in E$. Then $H^2(\operatorname{Gal}(E/F),E^\times)=0$.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Proposition 13.6, proof of (b), p. 87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory Limits Additive Rep
variable {F E : Type} [Field F] [Field E] [Algebra F E]
set_option backward.isDefEq.respectTransparency false
attribute [local instance] IsCyclic.commGroup

theorem WeilConjectures.GaloisCohomology.isZero_H2_units_of_norm [FiniteDimensional F E] [IsGalois F E] [IsCyclic Gal(E/F)]
    (hN : ∀ a : F, a ≠ 0 → ∃ b : E, Algebra.norm F b = a) :
    IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits F E) 2) := by sorry
