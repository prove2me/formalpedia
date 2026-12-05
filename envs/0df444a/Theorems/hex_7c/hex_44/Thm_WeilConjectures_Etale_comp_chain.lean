-- Prove2me | Theorems.hex_7c.hex_44.Thm_WeilConjectures_Etale_comp_chain
-- name    : WeilConjectures.Etale.comp_chain
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:37.539546+00:00
-- url     : https://prove2.me/theorems/7c44b773-d022-58e3-9886-3d9bcbd31f9c
-- title:
--   A composition identity in a category (first form)
-- statement:
--   In a category, given $c\circ f_m=f_{bc}\circ f_n$, $b\circ f_{bc}=f_s\circ e_i$, $s\circ f_s=\mathrm{split}$ and $\iota\circ\mathrm{split}=t\circ\iota'$ (diagrammatic order), one has $\iota\circ(s\circ b\circ c)\circ f_m=t\circ\iota'\circ e_i\circ f_n$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {A : Type} [CommRing A]

theorem WeilConjectures.Etale.comp_chain {C : Type*} [Category C] {Lm Ln Sm Sn P Q R B E : C}
    (ι : Lm ⟶ Sm) (s : Sm ⟶ P) (b : P ⟶ Q) (c : Q ⟶ R) (fm : R ⟶ E) (fbc : Q ⟶ B)
    (fn : B ⟶ E) (fs : P ⟶ Sn) (ei : Sn ⟶ B) (split : Sm ⟶ Sn) (t : Lm ⟶ Ln) (ι' : Ln ⟶ Sn)
    (h4 : c ≫ fm = fbc ≫ fn) (h3 : b ≫ fbc = fs ≫ ei) (h1 : s ≫ fs = split)
    (h2 : ι ≫ split = t ≫ ι') :
    ι ≫ (s ≫ b ≫ c) ≫ fm = t ≫ ι' ≫ ei ≫ fn := by sorry
