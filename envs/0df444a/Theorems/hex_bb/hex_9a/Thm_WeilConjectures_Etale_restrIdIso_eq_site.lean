-- Prove2me | Theorems.hex_bb.hex_9a.Thm_WeilConjectures_Etale_restrIdIso_eq_site
-- name    : WeilConjectures.Etale.restrIdIso_eq_site
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:29.120154+00:00
-- url     : https://prove2.me/theorems/bb9ad31b-2046-5c2e-8181-e447359545b7
-- title:
--   The identification $1^*\cong\mathrm{id}$ through the étale site
-- statement:
--   For a scheme $X$, the identification of the restriction along $1_X$ with the identity is the sheaf pushforward of the identification of the étale-site functor of $1_X$ with the identity.
-- source:
--   No published statement of this exact form was found in SGA 4, SGA 4½, Freitag–Kiehl or the Stacks Project; auxiliary lemma of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_db.hex_1d.Def_WeilConjectures_Etale_EtaleMapIdIso
import Definitions.hex_6b.hex_b1.Def_WeilConjectures_Etale_SplitCovers

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open private FiniteFields.Etale.smallEtaleBaseChangeIdIso from Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
variable {X : Scheme.{0}}

theorem WeilConjectures.Etale.restrIdIso_eq_site (X : Scheme.{0}) :
    (restrIdIso X).hom =
      (Functor.sheafPushforwardContinuousIso (etaleMapIdIso X) Ab.{1} (smallEtaleSiteTopology X)
        (smallEtaleSiteTopology X)).hom := by sorry
