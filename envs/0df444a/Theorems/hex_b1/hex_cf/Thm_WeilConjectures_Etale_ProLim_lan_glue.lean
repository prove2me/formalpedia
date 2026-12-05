-- Prove2me | Theorems.hex_b1.hex_cf.Thm_WeilConjectures_Etale_ProLim_lan_glue
-- name    : WeilConjectures.Etale.ProLim.lan_glue
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:51.192681+00:00
-- url     : https://prove2.me/theorems/b1cf05de-99f0-5d6f-986b-769f20d48058
-- title:
--   Gluing sections of the left Kan extension along a finite descended cover
-- statement:
--   Let $Y$ be a scheme (universe $u$), $E:I\to Y_{ét}$ a cofiltered diagram of étale $Y$-schemes with affine transition maps and quasi-compact quasi-separated members, $c$ a limit cone of the underlying schemes with vertex $X_\infty$, and $p:X_\infty\to Y$ the induced map. Let $d_\alpha:V'_\alpha\to V$ ($\alpha$ in a finite set) be descended morphisms of quasi-compact quasi-separated objects whose base changes to $X_\infty$ jointly cover $V_\infty$. Sections $t_\alpha$ of the left Kan extension of $F$ on $V'_{\alpha,\infty}$ that agree on every common descended refinement glue to a section on $V_\infty$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_dd.hex_20.Def_WeilConjectures_Etale_ProLimitSep

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ProLim
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)}
variable (hc : IsLimit c) (p : c.pt ⟶ Y) (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
variable (F : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})
  {ι : Type u} [Finite ι] {i : I} {V : (E.obj i).left.Etale} [CompactSpace V.left]
  [QuasiSeparatedSpace V.left] {k : ι → I} {a : ∀ α, k α ⟶ i}
  {V' : ∀ α, (E.obj (k α)).left.Etale} [∀ α, CompactSpace (V' α).left]
  [∀ α, QuasiSeparatedSpace (V' α).left] (d : ∀ α, DescHom (a α) (V' α) V)
include hc hp

theorem WeilConjectures.Etale.ProLim.lan_glue (hsurj : ∀ x, ∃ α, x ∈ Set.range (descLim (c := c) (d α)).left)
    (t : ∀ α, ToType ((lanP p F).obj (op (limObj (c := c) (k α) (V' α)))))
    (hcomp : ∀ (m : I) (W : (E.obj m).left.Etale) [CompactSpace W.left]
      [QuasiSeparatedSpace W.left] (α β : ι) (bα : m ⟶ k α) (bβ : m ⟶ k β)
      (eα : DescHom bα W (V' α)) (eβ : DescHom bβ W (V' β)),
      descLim (c := c) ((d α).comp eα) = descLim (c := c) ((d β).comp eβ) →
        (lanP p F).map (descLim (c := c) eα).op (t α) =
          (lanP p F).map (descLim (c := c) eβ).op (t β)) :
    ∃ s : ToType ((lanP p F).obj (op (limObj (c := c) i V))),
      ∀ α, (lanP p F).map (descLim (c := c) (d α)).op s = t α := by sorry
