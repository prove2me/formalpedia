-- Prove2me | Theorems.hex_58.hex_5d.Thm_WeilConjectures_Etale_ProLim_exists_desc_local
-- name    : WeilConjectures.Etale.ProLim.exists_desc_local
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:13.125235+00:00
-- url     : https://prove2.me/theorems/585dc74b-920b-5253-ab05-864a9874d6f0
-- title:
--   Étale schemes over a limit of affine schemes locally descend to a stage
-- statement:
--   Let $D:I\to\mathrm{Sch}$ be a cofiltered diagram of affine schemes with limit $c$ (universe $u$), $f:U\to\lim D$ étale and $u\in U$. There are a stage $l$, an étale $g:V\to D_l$ with $V$ affine and a map $V\times_{D_l}\lim D\to U$ over $\lim D$ whose image contains $u$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Polynomial
set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false
universe u
variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ i, IsAffine (D.obj i)] {c : Cone D}

theorem WeilConjectures.Etale.ProLim.exists_desc_local (hc : IsLimit c) {U : Scheme.{u}} (f : U ⟶ c.pt) [Etale f] (u : U) :
    ∃ (l : I) (V : Scheme.{u}) (_ : IsAffine V) (g : V ⟶ D.obj l) (_ : Etale g)
      (h : pullback g (c.π.app l) ⟶ U), h ≫ f = pullback.snd _ _ ∧ u ∈ Set.range h := by sorry
