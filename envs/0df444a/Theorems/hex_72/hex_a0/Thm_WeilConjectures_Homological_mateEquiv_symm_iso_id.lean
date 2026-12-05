-- Prove2me | Theorems.hex_72.hex_a0.Thm_WeilConjectures_Homological_mateEquiv_symm_iso_id
-- name    : WeilConjectures.Homological.mateEquiv_symm_iso_id
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:29.762159+00:00
-- url     : https://prove2.me/theorems/72a064dc-b203-5c12-9664-93fed1864173
-- title:
--   The mate of a square of identity-like functors
-- statement:
--   For an adjunction $L\dashv R$, isomorphisms $e_G:G\cong\mathrm{id}$, $e_H:H\cong\mathrm{id}$ and $\beta:RG\to HR$ given by $e_G$ and $e_H^{-1}$, the mate of $\beta$ followed by $e_H$ at $LM$ is $L(e_G)$ at $M$.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Homological.mateEquiv_symm_iso_id {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D} {R : D ⥤ C}
    (adj : L ⊣ R) {G : C ⥤ C} {H : D ⥤ D} (eG : G ≅ 𝟭 C) (eH : H ≅ 𝟭 D) (β : R ⋙ G ⟶ H ⋙ R)
    (hβ : ∀ N, β.app N = eG.hom.app (R.obj N) ≫ R.map (eH.inv.app N)) (M : C) :
    ((mateEquiv adj adj).symm β).app M ≫ eH.hom.app (L.obj M) = L.map (eG.hom.app M) := by sorry
