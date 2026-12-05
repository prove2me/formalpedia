-- Prove2me | Theorems.hex_52.hex_b9.Thm_WeilConjectures_Etale_ProLim_surjective_toSheafify
-- name    : WeilConjectures.Etale.ProLim.surjective_toSheafify
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:44:01.083164+00:00
-- url     : https://prove2.me/theorems/52b9e5f0-8a9f-56b1-adae-e9323d64d431
-- title:
--   Sheafification of the Kan extension to a limit is surjective on descended objects
-- statement:
--   Let $Y$ be a scheme (universe $u$), $E:I\to Y_{ét}$ a cofiltered diagram of étale $Y$-schemes with affine transition maps and quasi-compact quasi-separated members, $c$ a limit cone of the underlying schemes with vertex $X_\infty$, and $p:X_\infty\to Y$ the induced map. For every abelian sheaf $F$ on $Y_{ét}$ and every quasi-compact quasi-separated étale $E_i$-object $V$, the sheafification map of the left Kan extension of $F$ to $X_\infty$ is surjective on sections over $V_\infty$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_19.hex_3c.Def_WeilConjectures_Etale_ProLimitSections

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ProLim
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
variable {Y : Scheme.{u}} {I : Type u} [SmallCategory I] [IsCofiltered I]
  {E : I ⥤ Y.Etale} {c : Cone (Ed E)} (hc : IsLimit c) (p : c.pt ⟶ Y)
  (hp : ∀ i, c.π.app i ≫ (E.obj i).hom = p)
  [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
  (F : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1})
include hc hp

theorem WeilConjectures.Etale.ProLim.surjective_toSheafify (i : I) (V : (E.obj i).left.Etale) [CompactSpace V.left]
    [QuasiSeparatedSpace V.left] :
    Function.Surjective ((toSh p F).app (op (limObj (c := c) i V))) := by sorry
