-- Prove2me | Theorems.hex_76.hex_84.Thm_WeilConjectures_Homological_mateEquiv_symm_hcomp_conjugate_app
-- name    : WeilConjectures.Homological.mateEquiv_symm_hcomp_conjugate_app
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:00:29.570599+00:00
-- url     : https://prove2.me/theorems/768441da-3b21-5414-9ec6-75308fbf6b7c
-- title:
--   Mates of horizontally pasted squares, componentwise
-- statement:
--   Componentwise form of `mateEquiv_symm_hcomp_conjugate` at an object $K$.
--   A *two-square* (`TwoSquare T L R B`) is a natural transformation $T\circ R\to L\circ B$; `hComp`/`vComp` paste two-squares, and `whiskerLeft`/`whiskerRight`/`whiskerTop`/`whiskerBottom` compose them with natural transformations.
-- source:
--   J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.3.5)–(3.3.7), pp. 90–91 (conjugate maps, characterized by units and counits); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, Proposition (3.7.2)(ii), pp. 119–121 (compatibility of base change maps with composition, diagram (3.7.2.2)); J. Ayoub, Les six opérations de Grothendieck et le formalisme des cycles évanescents dans le monde motivique (Astérisque 314–315, SMF, 2007), author's version of the thesis, pages of that version, Proposition 1.1.12 (compatibility of mates with horizontal composition), pp. 11–12; E. Cheng, N. Gurski, E. Riehl, Multivariable adjunctions and mates, arXiv:1208.4520v2, Theorem 1.2 (Kelly–Street: taking mates is an isomorphism of double categories), p. 7. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory
open TwoSquare
variable {CY CY' CY'' CX CX' CX'' : Type*} [Category* CY] [Category* CY'] [Category* CY'']
  [Category* CX] [Category* CX'] [Category* CX'']
  {L₁ : CY ⥤ CY'} {R₁ : CY' ⥤ CY} {L₃ : CY' ⥤ CY''} {R₃ : CY'' ⥤ CY'}
  {L₁₃ : CY ⥤ CY''} {R₁₃ : CY'' ⥤ CY}
  {L₂ : CX ⥤ CX'} {R₂ : CX' ⥤ CX} {L₄ : CX' ⥤ CX''} {R₄ : CX'' ⥤ CX'}
  {L₂₄ : CX ⥤ CX''} {R₂₄ : CX'' ⥤ CX}
  {G₀ : CY ⥤ CX} {G₁ : CY' ⥤ CX'} {G₂ : CY'' ⥤ CX''}
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (adj₃ : L₃ ⊣ R₃) (adj₄ : L₄ ⊣ R₄)
  (adj₁₃ : L₁₃ ⊣ R₁₃) (adj₂₄ : L₂₄ ⊣ R₂₄)

theorem WeilConjectures.Homological.mateEquiv_symm_hcomp_conjugate_app (e₁ : TwoSquare R₁ G₁ G₀ R₂)
    (e₂ : TwoSquare R₃ G₂ G₁ R₄) (e : TwoSquare R₁₃ G₂ G₀ R₂₄) (c₁₃ : R₁₃ ⟶ R₃ ⋙ R₁)
    (c₂₄ : R₂₄ ⟶ R₄ ⋙ R₂) (φ₁₃ : L₁ ⋙ L₃ ⟶ L₁₃) (φ₂₄ : L₂ ⋙ L₄ ⟶ L₂₄)
    (hφ₁₃ : conjugateEquiv adj₁₃ (adj₁.comp adj₃) φ₁₃ = c₁₃)
    (hφ₂₄ : conjugateEquiv adj₂₄ (adj₂.comp adj₄) φ₂₄ = c₂₄)
    (h : e.whiskerBottom c₂₄ = (e₂ ≫ₕ e₁).whiskerTop c₁₃) (K : CY) :
    φ₂₄.app (G₀.obj K) ≫ ((mateEquiv adj₁₃ adj₂₄).symm e).app K =
      L₄.map (((mateEquiv adj₁ adj₂).symm e₁).app K) ≫
        ((mateEquiv adj₃ adj₄).symm e₂).app (L₁.obj K) ≫ G₂.map (φ₁₃.app K) := by sorry
