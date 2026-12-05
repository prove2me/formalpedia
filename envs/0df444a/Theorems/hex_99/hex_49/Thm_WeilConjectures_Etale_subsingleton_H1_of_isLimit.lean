-- Prove2me | Theorems.hex_99.hex_49.Thm_WeilConjectures_Etale_subsingleton_H1_of_isLimit
-- name    : WeilConjectures.Etale.subsingleton_H1_of_isLimit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:00:11.578252+00:00
-- url     : https://prove2.me/theorems/9949f775-5dda-5c9f-8c38-db29f741ea86
-- title:
--   $H^1$ of a limit vanishes if classes die along the system
-- statement:
--   Let $Y$ be a scheme and $(E_i)$ a cofiltered system of étale $Y$-schemes with affine transition maps and quasi-compact quasi-separated $E_i$, with limit $X$ (a limit cone of the underlying schemes, compatible with the maps to $Y$), and $M$ finite. If for every $j$ and $\xi\in H^1(E_j,M)$ there is $j'\to j$ with $\xi$ restricting to $0$ on $E_{j'}$, then $H^1(X,M)$ has at most one element.
--
--   Here $H^1(X,M)=\operatorname{Ext}^1(\mathbb Z_X,M_X)$ on the small étale site (Lean `H1`), and `res1` is the restriction map along a morphism.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 51.3 (tag 09YQ), p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_84.Def_WeilConjectures_P1Proper_Torsor0A5G

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.P1Proper.Torsor0A5G
open WeilConjectures.Etale.CohPb
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.Etale.subsingleton_H1_of_isLimit {Y : Scheme.{u}} {I : Type u} [SmallCategory I]
    [IsCofiltered I] {E : I ⥤ Y.Etale} {c : Cone (ProLim.Ed E)} (hc : IsLimit c)
    (p : c.pt ⟶ Y) (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
    [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left] [∀ i, CompactSpace (E.obj i).left]
    [∀ i, QuasiSeparatedSpace (E.obj i).left] (M : Ab.{u + 1}) [Finite M]
    (h : ∀ (j : I) (ξ : H1 (E.obj j).left M), ∃ (j' : I) (a : j' ⟶ j),
      res1 (E.map a).left M ξ = 0) :
    Subsingleton (H1 c.pt M) := by sorry
