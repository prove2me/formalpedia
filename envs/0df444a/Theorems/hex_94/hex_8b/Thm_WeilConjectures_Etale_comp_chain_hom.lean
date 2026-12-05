-- Prove2me | Theorems.hex_94.hex_8b.Thm_WeilConjectures_Etale_comp_chain_hom
-- name    : WeilConjectures.Etale.comp_chain_hom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:37.670296+00:00
-- url     : https://prove2.me/theorems/948bc578-ca67-5006-b1b9-c7eeb8211543
-- title:
--   A composition identity in a category (second form)
-- statement:
--   In a category (diagrammatic order), if $\mathrm{fst}\circ e_h=\mathrm{snd}\circ l_i$, $e_i\circ\mathrm{snd}=s_p$ and $\iota\circ s_p=\mathrm{id}$, then $(\iota\circ e_i\circ\mathrm{fst})\circ e_h=l_i$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {A : Type} [CommRing A]

theorem WeilConjectures.Etale.comp_chain_hom {C : Type*} [Category C] {L S' P Eo Uo : C} (ι : L ⟶ S') (ei : S' ⟶ P)
    (fst : P ⟶ Eo) (snd : P ⟶ L) (eh : Eo ⟶ Uo) (li : L ⟶ Uo) (sp : S' ⟶ L)
    (h1 : fst ≫ eh = snd ≫ li) (h2 : ei ≫ snd = sp) (h3 : ι ≫ sp = 𝟙 L) :
    (ι ≫ ei ≫ fst) ≫ eh = li := by sorry
