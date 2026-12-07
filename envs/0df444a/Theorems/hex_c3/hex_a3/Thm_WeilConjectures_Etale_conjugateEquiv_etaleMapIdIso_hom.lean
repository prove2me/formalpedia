-- Prove2me | Theorems.hex_c3.hex_a3.Thm_WeilConjectures_Etale_conjugateEquiv_etaleMapIdIso_hom
-- name    : WeilConjectures.Etale.conjugateEquiv_etaleMapIdIso_hom
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:41:53.502715+00:00
-- url     : https://prove2.me/theorems/c3a381b2-6f0c-54e8-8033-e2ea3bc6cdbc
-- title:
--   The étale-site identification for the identity is conjugate to base change along the identity
-- statement:
--   For a scheme $X$, the conjugate of the identification of the étale-site functor of $1_X$ with the identity, along the identity adjunction and the adjunction of $1_X$, is the inverse of the identification of base change along $1_X$ with the identity.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65), p. 38 (transformations of left adjoints and of right adjoints correspond); J. Lipman, Notes on Derived Functors and Grothendieck Duality, Lecture Notes in Math. 1960, Springer, 2009, (3.6.5), condition 1) (normalization), p. 111. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_db.hex_1d.Def_WeilConjectures_Etale_EtaleMapIdIso

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open private FiniteFields.Etale.smallEtaleBaseChangeIdIso from Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity

theorem WeilConjectures.Etale.conjugateEquiv_etaleMapIdIso_hom (X : Scheme.{0}) :
    conjugateEquiv Adjunction.id (etaleMapAdj (𝟙 X)) (etaleMapIdIso X).hom =
      (FiniteFields.Etale.smallEtaleBaseChangeIdIso X).inv := by sorry
