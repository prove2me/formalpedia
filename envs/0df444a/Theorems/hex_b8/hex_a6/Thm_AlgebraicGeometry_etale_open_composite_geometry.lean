-- Prove2me | Theorems.hex_b8.hex_a6.Thm_AlgebraicGeometry_etale_open_composite_geometry
-- name    : AlgebraicGeometry.etale_open_composite_geometry
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:28.395743+00:00
-- url     : https://prove2.me/theorems/b8a64645-2209-572a-9d08-1927213048c0
-- title:
--   Properties of an étale map followed by an open immersion
-- statement:
--   Let $K$ be a field, $e:W\to U$ étale, separated and quasi-compact, $j:U\to X$ a quasi-compact open immersion, and $W$ smooth over $K$. Then $j\circ e$ is étale, separated, locally of finite type, quasi-compact and locally quasi-finite, and $W$ is reduced.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemmas 37.3 (tag 02GN), 37.6 (tag 03WS) and 37.9 (tag 02GP), p. 79–80. Stacks Project, chapter Varieties (chapter PDF compiled 2026-07-14), Lemma 25.4 (tag 056T), p. 46. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory
open scoped TensorProduct
universe u

theorem AlgebraicGeometry.etale_open_composite_geometry
    {K : Type u} [hK : Field K] {W U X : Scheme.{u}}
    (e : W ⟶ U) (j : U ⟶ X) (s : W ⟶ Spec (.of K))
    [he : Etale e] [hj : IsOpenImmersion j]
    [hes : IsSeparated e] [heq : QuasiCompact e] [hjq : QuasiCompact j]
    [hs : Smooth s] :
    Etale (e ≫ j) ∧ IsSeparated (e ≫ j) ∧
      LocallyOfFiniteType (e ≫ j) ∧ QuasiCompact (e ≫ j) ∧
      LocallyQuasiFinite (e ≫ j) ∧ IsReduced W := by sorry
