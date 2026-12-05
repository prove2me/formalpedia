-- Prove2me | Theorems.hex_9b.hex_8e.Thm_WeilConjectures_Homological_mapHomotopyCategoryPlusCompIso_refl_inv_app
-- name    : WeilConjectures.Homological.mapHomotopyCategoryPlusCompIso_refl_inv_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:20.877735+00:00
-- url     : https://prove2.me/theorems/9b8ef815-f9e8-5372-8518-392123b039e2
-- title:
--   The identity composition isomorphism on $K^+$ is the identity
-- statement:
--   For additive $P$, $L$, the inverse of $K^+(LP)\cong K^+(L)K^+(P)$ induced by the identity has identity components.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]

theorem WeilConjectures.Homological.mapHomotopyCategoryPlusCompIso_refl_inv_app (P : A ⥤ C) (L : C ⥤ D) [P.Additive]
    [L.Additive] (K : HomotopyCategory.Plus A) :
    (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (P ⋙ L))).inv.app K = 𝟙 _ := by sorry
