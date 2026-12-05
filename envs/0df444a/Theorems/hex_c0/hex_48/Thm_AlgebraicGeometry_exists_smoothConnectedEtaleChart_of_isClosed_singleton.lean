-- Prove2me | Theorems.hex_c0.hex_48.Thm_AlgebraicGeometry_exists_smoothConnectedEtaleChart_of_isClosed_singleton
-- name    : AlgebraicGeometry.exists_smoothConnectedEtaleChart_of_isClosed_singleton
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T22:09:28.840169+00:00
-- url     : https://prove2.me/theorems/c048b2ac-79a2-5660-976b-22a658295cc1
-- title:
--   Étale charts with geometrically connected fibres through a closed point
-- statement:
--   Let $K$ be algebraically closed, $S$ locally of finite type over $K$, $f:X\to S$ smooth and $x\in X$ a closed point. There are a smooth connected étale chart of $f$ (an affine $U$ étale over $X$, an affine $V$ étale over $S$, a smooth $U\to V$ with geometrically connected fibres and a section, compatible with $f$) and a point of $U$ mapping to $x$.
-- source:
--   Stacks Project, chapter More on Morphisms (chapter PDF compiled 2026-07-14), Lemma 38.8 (tag 0EY4), p. 113. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e4.hex_70.Def_AlgebraicGeometry_SmoothConnectedEtaleChart_SmoothEtaleChartsWithConnectedFibers

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

theorem AlgebraicGeometry.exists_smoothConnectedEtaleChart_of_isClosed_singleton
    {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}} (π : S ⟶ Spec (.of K))
    [LocallyOfFiniteType π] (f : X ⟶ S) [Smooth f] (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ (C : SmoothConnectedEtaleChart f) (y : C.U), C.toX y = x := by sorry
