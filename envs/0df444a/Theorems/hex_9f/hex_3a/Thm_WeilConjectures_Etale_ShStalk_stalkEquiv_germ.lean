-- Prove2me | Theorems.hex_9f.hex_3a.Thm_WeilConjectures_Etale_ShStalk_stalkEquiv_germ
-- name    : WeilConjectures.Etale.ShStalk.stalkEquiv_germ
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:29:44.404056+00:00
-- url     : https://prove2.me/theorems/9f3a6dcc-3f56-5d1c-9170-5b3f032fb406
-- title:
--   The stalk isomorphism for $R^qf_*$ on germs
-- statement:
--   Let $s:\operatorname{Spec}\Omega\to S$ be a geometric point with $\Omega$ separably closed, and $\mathcal O^{sh}_s$ (`OSh s`) the colimit of global sections over the affine étale neighbourhoods of $s$. For $f:Y\to S$ quasi-compact quasi-separated, the identification of $(R^qf_*G)_s$ with $H^q(Y\times_S\operatorname{Spec}\mathcal O^{sh}_s,G|)$ sends the germ of the class of $x\in\operatorname{Ext}^q(\mathbb Z[V\times_SY],G)$ to its image under the comparison map to the base change.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Theorem 53.1 (tag 03Q9): stalks of higher direct images via the strict henselization, p. 81. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_4b.hex_5a.Def_WeilConjectures_Etale_CartanHeavy1
import Definitions.hex_fd.hex_a2.Def_WeilConjectures_Etale_CartanHeavy2
import Definitions.hex_a2.hex_3b.Def_WeilConjectures_Etale_ProLimitCartanHeavy2
import Definitions.hex_c4.hex_a1.Def_WeilConjectures_Etale_ProLimitCompareHeavy1
import Definitions.hex_f2.hex_84.Def_WeilConjectures_Etale_ProLimitCompareHeavy2
import Definitions.hex_5f.hex_ca.Def_WeilConjectures_Etale_ProLimitCoverHeavy
import Definitions.hex_91.hex_fe.Def_WeilConjectures_Etale_ProLimitDescendedRefinementHeavy
import Definitions.hex_79.hex_05.Def_WeilConjectures_Etale_ProLimitStalkHeavy
import Mathlib

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.ShStalk
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
universe u
open ProLim
variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
variable {Y : Scheme.{u}} (f : Y ⟶ S) [QuasiCompact f] [QuasiSeparated f]

theorem WeilConjectures.Etale.ShStalk.stalkEquiv_germ (q : ℕ) (G : SmallEtaleAbelianSheaf Y) (j : I₀ s)
    (x : Ext (freeSheaf (Scheme.smallEtaleTopology Y) ((bcSys f (D₀ s)).obj j)) G q) :
    stalkEquiv s f q G ((Scheme.pointSmallEtale s).toPresheafFiber ((D₀ s).obj j)
      ((J₀ s).obj j).2 ((higherDirectImage f q).obj G).obj
        ((toHigherDirectImage f q G).app (op ((D₀ s).obj j)) x)) =
      ProLim.mu (c := cY s f) (psh s f) (hpY s f) q G j x := by sorry
