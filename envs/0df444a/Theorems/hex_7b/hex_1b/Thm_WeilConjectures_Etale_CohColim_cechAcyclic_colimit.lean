-- Prove2me | Theorems.hex_7b.hex_1b.Thm_WeilConjectures_Etale_CohColim_cechAcyclic_colimit
-- name    : WeilConjectures.Etale.CohColim.cechAcyclic_colimit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T05:12:59.930677+00:00
-- url     : https://prove2.me/theorems/7b1b14cd-83c4-53b1-b52f-3ff47d23701e
-- title:
--   A filtered colimit of Čech-acyclic sheaves is Čech-acyclic when sections on the nerve commute with the colimit
-- statement:
--   Let $\mathcal C$ be a category (objects in universe $u+1$, morphisms in $u$) with finite wide pullbacks and a Grothendieck topology $J$, and $c$ a cocone on a diagram $D:K\to\mathrm{Sh}(\mathcal C,J;\mathrm{Ab})$ over a filtered category $K$ along which the forgetful functor of abelian groups preserves colimits. Let $\mathcal U=\{U_i\to U\}$ be a family of morphisms with finitely many members. Assume that for every $n$ and every $\sigma:\{0,\dots,n\}\to I$, sections over the fibre product $U_{\sigma(0)}\times_U\cdots\times_UU_{\sigma(n)}$ commute with $c$, and that each $D(k)$ is Čech-acyclic for $\mathcal U$. Then $c.\mathrm{pt}$ is Čech-acyclic for $\mathcal U$: every Čech cocycle of positive degree is a coboundary.
-- source:
--   Auxiliary lemma of this formalization (Čech complexes and filtered colimits), a step towards Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 16.1 (tag 0739): cohomology commutes with filtered colimits on a site with a cofinal system of finite coverings, p. 24. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_22.Def_WeilConjectures_Etale_CohColimCech

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.CohColim
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u uK vK
open Cech
variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C]
  {J : GrothendieckTopology C}
  {K : Type uK} [Category.{vK} K] [IsFiltered K]
  [PreservesColimitsOfShape K (forget AddCommGrpCat.{u + 1})]
  {D : K ⥤ Sheaf J AddCommGrpCat.{u + 1}} {c : Cocone D}

theorem WeilConjectures.Etale.CohColim.cechAcyclic_colimit {U : C} (𝒰 : Family.{u + 1} U) [Finite 𝒰.ι]
    (hsec : ∀ {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι), SecColim c (nerve 𝒰 σ))
    (hD : ∀ k, CechAcyclic 𝒰 (D.obj k).obj) : CechAcyclic 𝒰 c.pt.obj := by sorry
