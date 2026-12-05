-- Prove2me | Theorems.hex_9d.hex_12.Thm_WeilConjectures_HigherDirectImage_Sp_stalk_sp
-- name    : WeilConjectures.HigherDirectImage.Sp.stalk_sp
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T18:24:53.472154+00:00
-- url     : https://prove2.me/theorems/9d122641-a04c-54e1-a6c7-be126b57e754
-- title:
--   The specialization map of $R^qf_*$ is `PhiSp`
-- statement:
--   For geometric points $\bar s,\bar t$ of a scheme $S$ (separably closed fields), a morphism of points $\alpha:\bar t\to\bar s$ (a morphism of the fibre functors) is a specialization, with specialization maps $\mathrm{sp}_\alpha:F_{\bar s}\to F_{\bar t}$ on stalks. For $f:Y\to S$ qcqs and $Y_{\bar s}^{sh}=Y\times_S\operatorname{Spec}O^{sh}_{\bar s}$, `PhiSp α f q G`: $H^q(Y^{sh}_{\bar s},G)\to H^q(Y^{sh}_{\bar t},G)$ is the pullback along the induced map $Y^{sh}_{\bar t}\to Y^{sh}_{\bar s}$. Through the identifications $(R^qf_*G)_{\bar s}\cong H^q(Y^{sh}_{\bar s},G)$, the specialization map of $R^qf_*G$ is `PhiSp α f q G`.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Remarks 75.1 and 75.2 (tags 0GJ3, 0GJ4), p. 132. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9), p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_a2.hex_3b.Def_WeilConjectures_Etale_ProLimitCartanHeavy2
import Definitions.hex_c4.hex_a1.Def_WeilConjectures_Etale_ProLimitCompareHeavy1
import Definitions.hex_f2.hex_84.Def_WeilConjectures_Etale_ProLimitCompareHeavy2
import Definitions.hex_5f.hex_ca.Def_WeilConjectures_Etale_ProLimitCoverHeavy
import Definitions.hex_91.hex_fe.Def_WeilConjectures_Etale_ProLimitDescendedRefinementHeavy
import Definitions.hex_79.hex_05.Def_WeilConjectures_Etale_ProLimitStalkHeavy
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
set_option maxHeartbeats 1000000

theorem WeilConjectures.HigherDirectImage.Sp.stalk_sp (q : ℕ) (G : SmallEtaleAbelianSheaf Y)
    (z : ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj G))) :
    WeilConjectures.Etale.ShStalk.stalkEquiv t f q G (sp α ((higherDirectImage f q).obj G) z) =
      PhiSp α f q G (WeilConjectures.Etale.ShStalk.stalkEquiv s f q G z) := by sorry
