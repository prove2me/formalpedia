-- Prove2me | Theorems.hex_c0.hex_ec.Thm_WeilConjectures_Etale_DerivedPushCocycle_mapHomotopyCategoryPlus_map_quotient
-- name    : WeilConjectures.Etale.DerivedPushCocycle.mapHomotopyCategoryPlus_map_quotient
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:17.416655+00:00
-- url     : https://prove2.me/theorems/c0ec9543-3b27-5c53-9242-bc639f83b337
-- title:
--   An additive functor on $K^+$ is computed termwise on maps of complexes
-- statement:
--   For an additive $F$ and a map of bounded below complexes $f$, $F$ applied on $K^+$ to the class of $f$ is the class of $F(f)$.
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 13.16.9 (tag 015F), p. 60. Termwise computation on bounded below complexes. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits DerivedCategory
variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]

theorem WeilConjectures.Etale.DerivedPushCocycle.mapHomotopyCategoryPlus_map_quotient {F : A ⥤ B} [F.Additive]
    {L L' : CochainComplex.Plus A} (f : L ⟶ L') :
    F.mapHomotopyCategoryPlus.map ((HomotopyCategory.Plus.quotient A).map f) =
      (HomotopyCategory.Plus.quotient B).map (F.mapCochainComplexPlus.map f) := by sorry
