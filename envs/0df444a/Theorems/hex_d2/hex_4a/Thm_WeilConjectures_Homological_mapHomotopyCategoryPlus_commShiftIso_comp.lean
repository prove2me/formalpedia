-- Prove2me | Theorems.hex_d2.hex_4a.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlus_commShiftIso_comp
-- name    : WeilConjectures.Homological.mapHomotopyCategoryPlus_commShiftIso_comp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T20:46:20.270148+00:00
-- url     : https://prove2.me/theorems/d24a363e-7c2c-5a1c-ba86-529ac0f24582
-- title:
--   Commutation with shifts of a composite on $K^+$
-- statement:
--   For additive $P$, $L$ and $a$, the commutation of $K^+(L)$ with shifts at $K^+(P)K$ composed with $K^+(L)$ of that of $K^+(P)$ is the commutation of $K^+(LP)$ with shifts.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (1.5), pp. 21–22 ($\Delta$-functors, their composition and morphisms). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]

theorem WeilConjectures.Homological.mapHomotopyCategoryPlus_commShiftIso_comp (P : A ⥤ C) (L : C ⥤ D) [P.Additive]
    [L.Additive] (a : ℤ) (K : HomotopyCategory.Plus A) :
    L.mapHomotopyCategoryPlus.map ((P.mapHomotopyCategoryPlus.commShiftIso a).hom.app K) ≫
        (L.mapHomotopyCategoryPlus.commShiftIso a).hom.app (P.mapHomotopyCategoryPlus.obj K) =
      ((P ⋙ L).mapHomotopyCategoryPlus.commShiftIso a).hom.app K := by sorry
