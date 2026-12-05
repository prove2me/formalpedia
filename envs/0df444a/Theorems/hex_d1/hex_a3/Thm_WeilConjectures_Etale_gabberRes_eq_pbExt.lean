-- Prove2me | Theorems.hex_d1.hex_a3.Thm_WeilConjectures_Etale_gabberRes_eq_pbExt
-- name    : WeilConjectures.Etale.gabberRes_eq_pbExt
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:24.774529+00:00
-- url     : https://prove2.me/theorems/d1a3749f-0b15-5dd2-bca3-a21e29d559a9
-- title:
--   Restriction in $\operatorname{Ext}$ through pullback
-- statement:
--   For $\pi:Z\to X$ and an abelian sheaf $F$ on the small étale site of $X$, the restriction map on $\operatorname{Ext}^1(\mathbb Z_X,F)$ along $\pi$ equals pullback of extensions followed by composition with the canonical section of $Z\to Z\times_XX$.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8d.hex_a6.Def_WeilConjectures_Etale_CohPullback
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.Etale.CohPb
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u

theorem WeilConjectures.Etale.gabberRes_eq_pbExt {X Z : Scheme.{u}} (π : Z ⟶ X) (F : SmallEtaleAbelianSheaf X)
    (y : Ext (freeSheaf (smallEtaleSiteTopology X) (topEtale X)) F 1) :
    WeilConjectures.Etale.GabberAffine.res π F 1 y =
      (Ext.mk₀ ((freeSheafFunctor _).map (WeilConjectures.Etale.GabberAffine.tZ π))).comp
        (pbExt π 1 F (topEtale X) y) (zero_add 1) := by sorry
