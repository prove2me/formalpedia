-- Prove2me | Theorems.hex_82.hex_8c.Thm_WeilConjectures_Etale_comp_chain_structure
-- name    : WeilConjectures.Etale.comp_chain_structure
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:39.379006+00:00
-- url     : https://prove2.me/theorems/828c1489-2fcb-5bf4-bae3-8157e118e803
-- title:
--   A composition identity in a category (third form)
-- statement:
--   In a category (diagrammatic order), if $\mathrm{fst}\circ e_h=\mathrm{snd}\circ l_i$, $e_i\circ\mathrm{snd}=s_p$, $\iota\circ s_p=\mathrm{id}$ and $l_i\circ u_i=l_{qp}\circ q_i$, then $(\iota\circ e_i\circ\mathrm{fst})\circ e_h\circ u_i=l_{qp}\circ q_i$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {A : Type} [CommRing A]

theorem WeilConjectures.Etale.comp_chain_structure {C : Type*} [Category C] {L S' P Eo Uo X Q : C}
    (ι : L ⟶ S') (ei : S' ⟶ P) (fst : P ⟶ Eo) (snd : P ⟶ L) (eh : Eo ⟶ Uo) (li : L ⟶ Uo)
    (ui : Uo ⟶ X) (sp : S' ⟶ L) (lqp : L ⟶ Q) (qi : Q ⟶ X)
    (ha : fst ≫ eh = snd ≫ li) (hb : ei ≫ snd = sp) (hc : ι ≫ sp = 𝟙 L)
    (hd : li ≫ ui = lqp ≫ qi) : (ι ≫ ei ≫ fst) ≫ eh ≫ ui = lqp ≫ qi := by sorry
