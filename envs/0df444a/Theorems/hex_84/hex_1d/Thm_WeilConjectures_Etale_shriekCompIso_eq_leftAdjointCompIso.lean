-- Prove2me | Theorems.hex_84.hex_1d.Thm_WeilConjectures_Etale_shriekCompIso_eq_leftAdjointCompIso
-- name    : WeilConjectures.Etale.shriekCompIso_eq_leftAdjointCompIso
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:58:21.833533+00:00
-- url     : https://prove2.me/theorems/841d03a0-0a68-5bcf-9cc5-90c3c0aac09d
-- title:
--   The composition isomorphism of extensions by zero is induced by adjunction
-- statement:
--   For étale $j$, $k$, $(kj)_!\cong k_!j_!$ is the inverse of the isomorphism of left adjoints induced by $(kj)^*\cong j^*k^*$.
-- source:
--   Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.9 (tag 0DV0), p. 38 (the composite of adjoints is adjoint); Stacks Project, chapter Categories (chapter PDF compiled 2026-07-14), Lemma 4.24.8 (tag 0B65), p. 38 (transformations of left adjoints and of right adjoints correspond). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_3e.Def_WeilConjectures_Etale_ShriekBaseChange

open WeilConjectures
open WeilConjectures.Etale
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
universe u

theorem WeilConjectures.Etale.shriekCompIso_eq_leftAdjointCompIso {U V Z : Scheme.{u}} (j : U ⟶ V) (k : V ⟶ Z) [Etale j] [Etale k] :
    shriekCompIso j k = (Adjunction.leftAdjointCompIso (shriekAdj j) (shriekAdj k) (shriekAdj (j ≫ k))
      (restrCompIso j k).symm).symm := by sorry
