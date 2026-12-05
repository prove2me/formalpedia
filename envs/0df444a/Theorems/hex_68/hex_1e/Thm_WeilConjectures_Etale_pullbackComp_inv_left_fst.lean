-- Prove2me | Theorems.hex_68.hex_1e.Thm_WeilConjectures_Etale_pullbackComp_inv_left_fst
-- name    : WeilConjectures.Etale.pullbackComp_inv_left_fst
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:11.054928+00:00
-- url     : https://prove2.me/theorems/681e0c5f-7495-5203-9684-5440f0d0329a
-- title:
--   Iterated pullback of étale objects and first projections
-- statement:
--   For $f:X\to Y$, $g:Y\to Z$, $fg=f\circ g$ and an étale $Z$-scheme $B$, the comparison isomorphism between the pullback along $fg$ and the iterated pullback, followed by the first projection of $B\times_ZX$, equals the composite of first projections.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
variable {A : Type} [CommRing A]

theorem WeilConjectures.Etale.pullbackComp_inv_left_fst {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (fg : X ⟶ Z)
    (hfg : fg = f ≫ g) (B : Z.Etale) :
    ((MorphismProperty.Over.pullbackComp (P := @Etale) (Q := ⊤) f g (fg := fg)
      (hfg := hfg)).app B).inv.left ≫ pullback.fst B.hom fg =
        pullback.fst (pullback.snd B.hom g) f ≫ pullback.fst B.hom g := by sorry
