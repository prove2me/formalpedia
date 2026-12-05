-- Prove2me | Theorems.hex_b4.hex_0e.Thm_WeilConjectures_Etale_isClosed_singleton_image_of_algClosed
-- name    : WeilConjectures.Etale.isClosed_singleton_image_of_algClosed
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:19.607951+00:00
-- url     : https://prove2.me/theorems/b40e8f5e-ccb9-5be2-8a79-32496088f538
-- title:
--   Morphisms of schemes locally of finite type over a field map closed points to closed points
-- statement:
--   Let $K$ be algebraically closed, $X$, $Y$ locally of finite type over $K$ and $g:X\to Y$ a morphism over $K$. If $x\in X$ is a closed point, then $g(x)$ is a closed point of $Y$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 29.16.8 (tag 01TB), p. 30. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry

theorem WeilConjectures.Etale.isClosed_singleton_image_of_algClosed {K : Type} [Field K] [IsAlgClosed K] {X Y : Scheme.{0}}
    (fX : X ⟶ Spec (.of K)) [LocallyOfFiniteType fX] (fY : Y ⟶ Spec (.of K)) [LocallyOfFiniteType fY]
    (g : X ⟶ Y) (hg : g ≫ fY = fX) (x : X) (hx : IsClosed ({x} : Set X)) :
    IsClosed ({g x} : Set Y) := by sorry
