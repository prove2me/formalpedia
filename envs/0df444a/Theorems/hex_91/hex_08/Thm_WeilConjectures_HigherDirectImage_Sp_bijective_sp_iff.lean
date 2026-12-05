-- Prove2me | Theorems.hex_91.hex_08.Thm_WeilConjectures_HigherDirectImage_Sp_bijective_sp_iff
-- name    : WeilConjectures.HigherDirectImage.Sp.bijective_sp_iff
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:24:53.560537+00:00
-- url     : https://prove2.me/theorems/91082acf-fe80-575f-b95e-7f10d211450f
-- title:
--   Specialization on $R^qf_*$ and the pullback `PhiSp`
-- statement:
--   For geometric points $\bar s,\bar t$ of a scheme $S$ (separably closed fields), a morphism of points $\alpha:\bar t\to\bar s$ (a morphism of the fibre functors) is a specialization, with specialization maps $\mathrm{sp}_\alpha:F_{\bar s}\to F_{\bar t}$ on stalks. For $f:Y\to S$ qcqs and $Y_{\bar s}^{sh}=Y\times_S\operatorname{Spec}O^{sh}_{\bar s}$, `PhiSp α f q G`: $H^q(Y^{sh}_{\bar s},G)\to H^q(Y^{sh}_{\bar t},G)$ is the pullback along the induced map $Y^{sh}_{\bar t}\to Y^{sh}_{\bar s}$. The specialization map of $R^qf_*G$ for $\alpha$ is bijective if and only if `PhiSp α f q G` is.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remarks 75.1 and 75.2 (tags 0GJ3, 0GJ4), p. 132. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9), p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_eb.hex_26.Def_WeilConjectures_HigherDirectImage_SpStalk

open WeilConjectures WeilConjectures.HigherDirectImage
open WeilConjectures.HigherDirectImage.Sp
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim WeilConjectures.Etale.CohPb
universe u
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option synthInstance.maxHeartbeats 200000
variable {S : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
  {s : Spec (.of Ω) ⟶ S} {t : Spec (.of Ω') ⟶ S}
  (α : Scheme.pointSmallEtale t ⟶ Scheme.pointSmallEtale s)
variable {Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

theorem WeilConjectures.HigherDirectImage.Sp.bijective_sp_iff (q : ℕ) (G : SmallEtaleAbelianSheaf Y) :
    Function.Bijective (sp α ((higherDirectImage f q).obj G)) ↔
      Function.Bijective (PhiSp α f q G) := by sorry
