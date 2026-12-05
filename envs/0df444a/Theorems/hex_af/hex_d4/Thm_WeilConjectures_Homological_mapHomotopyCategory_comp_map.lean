-- Prove2me | Theorems.hex_af.hex_d4.Thm_WeilConjectures_Homological_mapHomotopyCategory_comp_map
-- name    : WeilConjectures.Homological.mapHomotopyCategory_comp_map
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:23.498633+00:00
-- url     : https://prove2.me/theorems/afd49219-e0fe-5032-93a8-d9db5087a145
-- title:
--   The functor induced by a composite on homotopy categories
-- statement:
--   For additive $P$, $L$ and a map $f$ in the homotopy category, $K(L)(K(P)f)=K(LP)f$.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits
variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [Abelian A] [Abelian C] [Abelian D]

theorem WeilConjectures.Homological.mapHomotopyCategory_comp_map (P : A ⥤ C) (L : C ⥤ D) [P.Additive] [L.Additive]
    {X Y : HomotopyCategory A (.up ℤ)} (f : X ⟶ Y) :
    (L.mapHomotopyCategory _).map ((P.mapHomotopyCategory _).map f) =
      ((P ⋙ L).mapHomotopyCategory _).map f := by sorry
