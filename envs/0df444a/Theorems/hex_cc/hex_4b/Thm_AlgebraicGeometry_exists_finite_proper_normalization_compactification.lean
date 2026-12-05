-- Prove2me | Theorems.hex_cc.hex_4b.Thm_AlgebraicGeometry_exists_finite_proper_normalization_compactification
-- name    : AlgebraicGeometry.exists_finite_proper_normalization_compactification
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:31.092895+00:00
-- url     : https://prove2.me/theorems/cc4bef79-3bf1-5e1e-914b-8f250e7fee4b
-- title:
--   A finite compactification over a proper base
-- statement:
--   Let $K$ be a field, $e:W\to U$ étale, separated and quasi-compact, $j:U\to X$ a quasi-compact open immersion, $b:X\to\operatorname{Spec}K$ proper, and $W$ smooth over $K$. There are an open immersion $W\to C$ and a finite $q:C\to X$ with $q\circ(W\to C)=j\circ e$ and $C$ proper over $K$.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 57.1 (tag 03GT), p. 150. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory

theorem AlgebraicGeometry.exists_finite_proper_normalization_compactification
    {K : Type} [hK : Field K] {W U X : Scheme.{0}}
    (e : W ⟶ U) (j : U ⟶ X) (b : X ⟶ Spec (CommRingCat.of K))
    [he : Etale e] [hj : IsOpenImmersion j]
    [hes : IsSeparated e] [heq : QuasiCompact e] [hjq : QuasiCompact j]
    [hb : IsProper b] [hs : Smooth ((e ≫ j) ≫ b)] :
    ∃ (C : Scheme.{0}) (i : W ⟶ C) (q : C ⟶ X),
      IsOpenImmersion i ∧ IsFinite q ∧ IsProper (q ≫ b) ∧
        i ≫ q = e ≫ j ∧ i ≫ (q ≫ b) = (e ≫ j) ≫ b := by sorry
