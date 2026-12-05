-- Prove2me | Theorems.hex_da.hex_e3.Thm_WeilConjectures_Etale_leftAdjointCompIso_shriek
-- name    : WeilConjectures.Etale.leftAdjointCompIso_shriek
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:57:53.433593+00:00
-- url     : https://prove2.me/theorems/dae31f83-c518-5aaf-8f6f-64b0fd198aab
-- title:
--   The composition isomorphism of extensions by zero is the one of left adjoints
-- statement:
--   For étale $j$, $k$, the isomorphism of left adjoints induced by $(kj)^*\cong j^*k^*$ for $j_!\dashv j^*$, $k_!\dashv k^*$, $(kj)_!\dashv(kj)^*$ is the inverse of $(kj)_!\cong k_!j_!$.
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

theorem WeilConjectures.Etale.leftAdjointCompIso_shriek {U V Z : Scheme.{u}} (j : U ⟶ V) (k : V ⟶ Z) [Etale j] [Etale k] :
    Adjunction.leftAdjointCompIso (shriekAdj j) (shriekAdj k) (shriekAdj (j ≫ k)) (restrCompIso j k).symm =
      (shriekCompIso j k).symm := by sorry
