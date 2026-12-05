-- Prove2me | Theorems.hex_5e.hex_8a.Thm_WeilConjectures_Etale_ProLim_mu_eq_zero
-- name    : WeilConjectures.Etale.ProLim.mu_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:22:44.881447+00:00
-- url     : https://prove2.me/theorems/5e8ab4cc-4881-59d7-8857-d68855e7b9ae
-- title:
--   A class dying on the limit dies at some stage
-- statement:
--   Let $Y$ be a scheme (universe $u$), $E:I\to Y_{ét}$ a cofiltered diagram of étale $Y$-schemes with affine transition maps and quasi-compact quasi-separated members, $c$ a limit cone of the underlying schemes with vertex $X_\infty$, and $p:X_\infty\to Y$ the induced map. If $x\in\operatorname{Ext}^q(\mathbb Z[E_j],G)$ maps to $0$ in $H^q(X_\infty,p^{*}G)$, there is $b:j'\to j$ with $x$ restricted to $E_{j'}$ equal to $0$.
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

theorem WeilConjectures.Etale.ProLim.mu_eq_zero (q : ℕ) (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) (j : I)
    (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) (E.obj j)) G q)
    (hx : mu p hp q G j x = 0) : ∃ (j' : I) (b : j' ⟶ j), res E q G b x = 0 := by sorry
