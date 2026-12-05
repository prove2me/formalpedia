-- Prove2me | Theorems.hex_84.hex_e7.Thm_WeilConjectures_Etale_shriekCompIso_id_left
-- name    : WeilConjectures.Etale.shriekCompIso_id_left
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:22.990836+00:00
-- url     : https://prove2.me/theorems/84e70af1-912f-54d7-a013-0d2cb1f05d6b
-- title:
--   Unit axiom for the composition of extensions by zero
-- statement:
--   For an étale $u:X\to T$, $(1u)_!\cong u_!1_!$ followed by $u_!$ of $1_!\cong\mathrm{id}$ and the unitor is the transport along $1\circ u=u$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization), p. 111; SGA 4, tome 3 (re-edition, Y. Laszlo et al.), Exp. XVII, 5.1.2, p. 214; Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65), p. 38 (transformations of left adjoints and of right adjoints correspond). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

theorem WeilConjectures.Etale.shriekCompIso_id_left {X T : Scheme.{0}} (u : X ⟶ T) [Etale u] :
    (shriekCompIso (𝟙 X) u).hom ≫ Functor.whiskerRight (shriekIdIso X).hom (shriek u) ≫
        (Functor.leftUnitor (shriek u)).hom =
      eqToHom (by simp only [Category.id_comp]) := by sorry
