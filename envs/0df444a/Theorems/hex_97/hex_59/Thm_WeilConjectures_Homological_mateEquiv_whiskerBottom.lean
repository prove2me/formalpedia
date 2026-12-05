-- Prove2me | Theorems.hex_97.hex_59.Thm_WeilConjectures_Homological_mateEquiv_whiskerBottom
-- name    : WeilConjectures.Homological.mateEquiv_whiskerBottom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:33.500202+00:00
-- url     : https://prove2.me/theorems/97596fe1-ca84-582f-b546-eab4f3c112b5
-- title:
--   Mates commute with whiskering on the bottom
-- statement:
--   For adjunctions $L_1\dashv R_1$, $L_2\dashv R_2$, a two-square $\beta$ and $\alpha:H\to H'$, the mate of $\beta$ whiskered on the bottom by $\alpha$ is the mate of $\beta$ whiskered on the left by $\alpha$.
--   A *two-square* (`TwoSquare T L R B`) is a natural transformation $T\circ R\to L\circ B$; `hComp` pastes two-squares horizontally, and `whiskerTop`/`whiskerBottom` precompose or postcompose with natural transformations.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); E. Cheng, N. Gurski, E. Riehl, Multivariable adjunctions and mates, arXiv:1208.4520v2, Theorem 1.2 (Kelly–Street: taking mates is an isomorphism of double categories), p. 7. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory
variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F]
  {G G' : C ⥤ E} {H H' : D ⥤ F} {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : E ⥤ F} {R₂ : F ⥤ E}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)

theorem WeilConjectures.Homological.mateEquiv_whiskerBottom (β : TwoSquare G L₁ L₂ H) (α : H ⟶ H') :
    mateEquiv adj₁ adj₂ (β.whiskerBottom α) = (mateEquiv adj₁ adj₂ β).whiskerLeft α := by sorry
