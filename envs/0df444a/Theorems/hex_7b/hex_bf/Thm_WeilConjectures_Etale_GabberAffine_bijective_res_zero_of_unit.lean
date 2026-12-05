-- Prove2me | Theorems.hex_7b.hex_bf.Thm_WeilConjectures_Etale_GabberAffine_bijective_res_zero_of_unit
-- name    : WeilConjectures.Etale.GabberAffine.bijective_res_zero_of_unit
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:21:11.92618+00:00
-- url     : https://prove2.me/theorems/7bbf5332-05df-52a8-b58f-724bd6617057
-- title:
--   Restriction to a closed subscheme is bijective in degree zero when the unit is bijective on global sections
-- statement:
--   Let $i:Z\to X$ be a morphism of schemes (universe $u$) and $F$ an abelian sheaf on $X_{ét}$. If the unit $F\to i_*i^{*}F$ is bijective on global sections, then the restriction map $H^0(X_{ét},F)\to H^0(Z_{ét},i^{*}F)$ is bijective.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_81.hex_19.Def_WeilConjectures_Etale_GabberRestriction

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.GabberAffine
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {X Z : Scheme.{u}} (i : Z ⟶ X)

theorem WeilConjectures.Etale.GabberAffine.bijective_res_zero_of_unit (F : SmallEtaleAbelianSheaf X)
    (hF : Function.Bijective (((smallEtalePullbackPushforwardAdjunction i).unit.app F).hom.app
      (op (topEtale X)))) :
    Function.Bijective (res i F 0) := by sorry
