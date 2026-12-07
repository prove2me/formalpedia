-- Prove2me | Theorems.hex_8c.hex_a3.Thm_WeilConjectures_Homological_exactDerivedAdjunction_unit_Q
-- name    : WeilConjectures.Homological.exactDerivedAdjunction_unit_Q
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:18:46.642404+00:00
-- url     : https://prove2.me/theorems/8ca3021c-8586-5931-8c3f-72c895c7793c
-- title:
--   The unit of the derived adjunction of exact functors on the image of a complex
-- statement:
--   For $a:L\dashv R$ between exact functors and a complex $K$, the unit of $D(L)\dashv D(R)$ at the image of $K$ is the image of the termwise unit followed by the factorization isomorphisms.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60 (an exact functor is computed termwise, hence commutes with cohomology). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_30.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactAdj

open WeilConjectures
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits
open WeilConjectures.PoincareDuality.TraceFK (exactDerivedAdjunction)
open private WeilConjectures.PoincareDuality.TraceFK.cochainAdjunction from Definitions.hex_30.hex_5a.Def_WeilConjectures_PoincareDuality_TraceFKDerivedExactAdj
variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]
  {L : A ⥤ B} {R : B ⥤ A} [L.Additive] [R.Additive]
  [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  [PreservesFiniteLimits R] [PreservesFiniteColimits R]

theorem WeilConjectures.Homological.exactDerivedAdjunction_unit_Q (a : L ⊣ R) (K : CochainComplex A ℤ) :
    (exactDerivedAdjunction a).unit.app (DerivedCategory.Q.obj K) =
      DerivedCategory.Q.map ((WeilConjectures.PoincareDuality.TraceFK.cochainAdjunction a).unit.app K) ≫
        R.mapDerivedCategoryFactors.inv.app ((L.mapHomologicalComplex _).obj K) ≫
        R.mapDerivedCategory.map (L.mapDerivedCategoryFactors.inv.app K) := by sorry
