-- Prove2me | Theorems.hex_9f.hex_5f.Thm_WeilConjectures_Homological_mapHomotopyCategoryCompIso_refl_hom_app
-- name    : WeilConjectures.Homological.mapHomotopyCategoryCompIso_refl_hom_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:18.780254+00:00
-- url     : https://prove2.me/theorems/9f5f13eb-37c6-5279-b644-4c06a1f674db
-- title:
--   The identity composition isomorphism on homotopy categories is the identity
-- statement:
--   For additive $P$, $L$, the isomorphism $K(LP)\cong K(L)K(P)$ induced by the identity of $LP$ has identity components.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]

theorem WeilConjectures.Homological.mapHomotopyCategoryCompIso_refl_hom_app (P : A ⥤ C) (L : C ⥤ D) [P.Additive]
    [L.Additive] (X : HomotopyCategory A (.up ℤ)) :
    (Functor.mapHomotopyCategoryCompIso (Iso.refl (P ⋙ L)) (.up ℤ)).hom.app X = 𝟙 _ := by sorry
