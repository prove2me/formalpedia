-- Prove2me | Theorems.hex_4c.hex_2a.Thm_WeilConjectures_Homological_mateEquiv_symm_vcomp_whisker
-- name    : WeilConjectures.Homological.mateEquiv_symm_vcomp_whisker
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:31.464859+00:00
-- url     : https://prove2.me/theorems/4c2a3a1b-cf51-5096-bcb4-dac5b71e2873
-- title:
--   Mates of vertically pasted squares, with whiskering by composition isomorphisms
-- statement:
--   For adjunctions $L_x\dashv R_x$, $L_y\dashv R_y$, $L_z\dashv R_z$, two-squares $e_1$, $e_2$, $e$ and transformations $c$, $c'$ with $(e_1\text{ then }e_2)$ whiskered by $c$ equal to $e$ whiskered by $c'$, the horizontal pasting of the mates of $e_1$ and $e_2$, whiskered on top by $c$, equals the mate of $e$ whiskered on the bottom by $c'$.
--   A *two-square* (`TwoSquare T L R B`) is a natural transformation $T\circ R\to L\circ B$; `hComp` pastes two-squares horizontally, and `whiskerTop`/`whiskerBottom` precompose or postcompose with natural transformations.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(ii), pp. 119–121 (compatibility of base change maps with composition, diagram (3.7.2.2)); J. Ayoub, Les six opérations de Grothendieck et le formalisme des cycles évanescents dans le monde motivique (Astérisque 314–315, SMF, 2007), author's version of the thesis, pages of that version, Proposition 1.1.11 (compatibility of mates with vertical composition), pp. 10–11; E. Cheng, N. Gurski, E. Riehl, Multivariable adjunctions and mates, arXiv:1208.4520v2, Theorem 1.2 (Kelly–Street: taking mates is an isomorphism of double categories), p. 7. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory
open TwoSquare
variable {A₁ A₂ B₁ B₂ C₁ C₂ : Type*} [Category* A₁] [Category* A₂] [Category* B₁]
  [Category* B₂] [Category* C₁] [Category* C₂]
  {Lx : A₂ ⥤ A₁} {Rx : A₁ ⥤ A₂} {Ly : B₂ ⥤ B₁} {Ry : B₁ ⥤ B₂} {Lz : C₂ ⥤ C₁} {Rz : C₁ ⥤ C₂}
  (adjx : Lx ⊣ Rx) (adjy : Ly ⊣ Ry) (adjz : Lz ⊣ Rz)
  {Pr : A₂ ⥤ B₂} {Pq : B₂ ⥤ C₂} {Prq : A₂ ⥤ C₂} {Pr' : A₁ ⥤ B₁} {Pq' : B₁ ⥤ C₁}
  {Prq' : A₁ ⥤ C₁}

theorem WeilConjectures.Homological.mateEquiv_symm_vcomp_whisker (e₁ : TwoSquare Rx Pr' Pr Ry) (e₂ : TwoSquare Ry Pq' Pq Rz)
    (e : TwoSquare Rx Prq' Prq Rz) (c : Prq ⟶ Pr ⋙ Pq) (c' : Prq' ⟶ Pr' ⋙ Pq')
    (h : (e₁ ≫ᵥ e₂).whiskerRight c = e.whiskerLeft c') :
    ((mateEquiv adjx adjy).symm e₁ ≫ₕ (mateEquiv adjy adjz).symm e₂).whiskerTop c =
      ((mateEquiv adjx adjz).symm e).whiskerBottom c' := by sorry
