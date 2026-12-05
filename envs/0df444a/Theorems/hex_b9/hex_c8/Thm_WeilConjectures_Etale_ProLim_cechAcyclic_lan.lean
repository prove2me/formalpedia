-- Prove2me | Theorems.hex_b9.hex_c8.Thm_WeilConjectures_Etale_ProLim_cechAcyclic_lan
-- name    : WeilConjectures.Etale.ProLim.cechAcyclic_lan
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T04:45:41.802158+00:00
-- url     : https://prove2.me/theorems/b9c87373-b397-5da1-97dc-750dd4476713
-- title:
--   The left Kan extension of an injective sheaf to a limit is Čech-acyclic on descended families
-- statement:
--   Let $Y$ be a scheme (universe $u$), $E:I\to Y_{ét}$ a cofiltered diagram of étale $Y$-schemes with affine transition maps and quasi-compact quasi-separated members, $c$ a limit cone of the underlying schemes with vertex $X_\infty$, and $p:X_\infty\to Y$ the induced map. For a finite family $\mathcal V$ of quasi-compact quasi-separated étale objects over a quasi-compact quasi-separated étale $E_m$-object $W$ and an injective abelian sheaf $G$ on $Y_{ét}$, the presheaf obtained by restricting the left Kan extension of $G$ along base change to $X_\infty$ is Čech-acyclic for $\mathcal V$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 51.3 (tag 09YQ): cohomology of a directed limit of quasi-compact quasi-separated schemes with affine transition maps is the colimit of the cohomologies, p. 75. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_c0.hex_af.Def_WeilConjectures_Etale_EtaleQcqs
import Definitions.hex_e2.hex_4a.Def_WeilConjectures_Etale_ProEtaleLimitKanExtension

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
open Cech
variable (m : I)
variable [∀ {i j : I} (a : i ⟶ j), IsAffineHom (E.map a).left]
  [∀ i, CompactSpace (E.obj i).left] [∀ i, QuasiSeparatedSpace (E.obj i).left]
include hc hp

theorem WeilConjectures.Etale.ProLim.cechAcyclic_lan {W : (E.obj m).left.Etale} (𝒱 : Family.{u + 1} W) [Finite 𝒱.ι]
    (hW : qcqsProp _ W) (hV : ∀ i, qcqsProp _ (𝒱.V i))
    (G : Sheaf (Scheme.smallEtaleTopology Y) Ab.{u + 1}) [Injective G] :
    CechAcyclic 𝒱 ((smallEtaleBaseChange (c.π.app m)).op ⋙
      (smallEtaleBaseChange p).op.lan.obj G.obj) := by sorry
