-- Prove2me | Theorems.hex_60.hex_4a.Thm_WeilConjectures_Etale_ProLim_mu_surjective
-- name    : WeilConjectures.Etale.ProLim.mu_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:23:01.35518+00:00
-- url     : https://prove2.me/theorems/604a7c6e-2e46-5208-b2e8-fd275090ec52
-- title:
--   Every cohomology class of a limit comes from a stage
-- statement:
--   Let $Y$ be a scheme (universe $u$), $E:I\to Y_{ét}$ a cofiltered diagram of étale $Y$-schemes with affine transition maps and quasi-compact quasi-separated members, $c$ a limit cone of the underlying schemes with vertex $X_\infty$, and $p:X_\infty\to Y$ the induced map. For every abelian sheaf $G$ on $Y_{ét}$ and every $q$, every class of $H^q(X_\infty,p^{*}G)$ is the image of a class of $\operatorname{Ext}^q(\mathbb Z[E_j],G)$ for some $j$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_04.Def_WeilConjectures_Etale_ProLimitGlobal

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ProLim
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
variable (i₀ : I)
include hc

theorem WeilConjectures.Etale.ProLim.mu_surjective (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})
    (z : Ext (freeSheaf (Scheme.smallEtaleTopology c.pt) (topEt c.pt)) ((pstar p).obj G) q) :
    ∃ (j : I) (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) (E.obj j)) G q),
      mu p hp q G j x = z := by sorry
