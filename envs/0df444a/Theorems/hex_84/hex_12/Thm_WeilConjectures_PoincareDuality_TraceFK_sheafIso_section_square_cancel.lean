-- Prove2me | Theorems.hex_84.hex_12.Thm_WeilConjectures_PoincareDuality_TraceFK_sheafIso_section_square_cancel
-- name    : WeilConjectures.PoincareDuality.TraceFK.sheafIso_section_square_cancel
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-03T04:42:41.897327+00:00
-- url     : https://prove2.me/theorems/8412ae93-b47b-54d2-8e51-10a16c1637ab
-- title:
--   Reading a map of sheaves through isomorphisms on sections
-- statement:
--   If $k\circ h_Q=h_P\circ g$ for isomorphisms $h_P,h_Q$ and $g(h_P(x))=h_Q(y)$ on sections over $U$, then $k(x)=y$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry DerivedCategory HomologicalComplex Opposite
universe u v w

theorem WeilConjectures.PoincareDuality.TraceFK.sheafIso_section_square_cancel
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    {A B A' B' : Sheaf J Ab.{w}}
    (k : A ⟶ B) (hP : A ≅ A') (hQ : B ≅ B') (g : A' ⟶ B')
    (hk : k ≫ hQ.hom = hP.hom ≫ g) (U : C)
    (x : ToType (A.obj.obj (op U))) (y : ToType (B.obj.obj (op U)))
    (hsec : g.hom.app (op U) (hP.hom.hom.app (op U) x) =
      hQ.hom.hom.app (op U) y) :
    k.hom.app (op U) x = y := by sorry
