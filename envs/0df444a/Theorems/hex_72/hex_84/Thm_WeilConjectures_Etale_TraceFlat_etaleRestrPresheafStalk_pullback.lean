-- Prove2me | Theorems.hex_72.hex_84.Thm_WeilConjectures_Etale_TraceFlat_etaleRestrPresheafStalk_pullback
-- name    : WeilConjectures.Etale.TraceFlat.etaleRestrPresheafStalk_pullback
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T08:59:51.251703+00:00
-- url     : https://prove2.me/theorems/72841a32-fdc9-5e3d-9e75-67f619824ac6
-- title:
--   The restriction stalk map is the pullback stalk isomorphism
-- statement:
--   For $j:U\to X$ étale (universe $0$), a geometric point $u$ of $U$ with separably closed field and $F$ on $X_{ét}$, the stalk map from $(j^{-1}_{\mathrm{res}}F)_u$ to $F_{ju}$, followed by the stalk isomorphism of $j^{*}$, is the stalk at $u$ of the identification of restriction with pullback.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_8a.Def_WeilConjectures_Etale_TraceFlatShriekStalkGenerator

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.TraceFlat
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
variable {U X : Scheme.{0}} (j : U ⟶ X) [Etale j]
  {K : Type} [Field K] [IsSepClosed K] (u : Spec (.of K) ⟶ U)
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.Etale.TraceFlat.etaleRestrPresheafStalk_pullback (F : SmallEtaleAbelianSheaf X) :
    etaleRestrPresheafStalk j (u ≫ j) ⟨u, rfl⟩ F.obj ≫ (sheafFiberPullbackIso j u).hom.app F =
      (Scheme.pointSmallEtale u).sheafFiber.map ((restrIsoPullback j).hom.app F) := by sorry
