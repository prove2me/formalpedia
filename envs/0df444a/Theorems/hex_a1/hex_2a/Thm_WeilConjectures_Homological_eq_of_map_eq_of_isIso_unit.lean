-- Prove2me | Theorems.hex_a1.hex_2a.Thm_WeilConjectures_Homological_eq_of_map_eq_of_isIso_unit
-- name    : WeilConjectures.Homological.eq_of_map_eq_of_isIso_unit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:32.134515+00:00
-- url     : https://prove2.me/theorems/a12a4a7e-cfcd-5ef1-bf56-d1e63d166d9c
-- title:
--   A left adjoint with invertible unit is faithful on isomorphic images
-- statement:
--   Let $L\dashv R$ with invertible unit, and $M\cong LA$, $N\cong LB$. Two maps $f,g:M\to N$ with $R(f)=R(g)$ are equal.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.4 (tag 07RB), p. 37; Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.70.4 (tag 0F70), p. 114. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory

theorem WeilConjectures.Homological.eq_of_map_eq_of_isIso_unit {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) [IsIso adj.unit] {A B : C} {M N : D} (eM : M ≅ L.obj A) (eN : N ≅ L.obj B)
    {f g : M ⟶ N} (h : R.map f = R.map g) : f = g := by sorry
