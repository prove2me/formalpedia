-- Prove2me | Theorems.hex_60.hex_20.Thm_WeilConjectures_Etale_CurveCd_isFinite_fromNormalization
-- name    : WeilConjectures.Etale.CurveCd.isFinite_fromNormalization
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:06:07.234224+00:00
-- url     : https://prove2.me/theorems/602036c0-6c5b-5c23-946f-ce14f6111f4f
-- title:
--   The relative normalization of a reduced scheme of finite type over a field is finite
-- statement:
--   Let $k$ be a field, $Y$ locally of finite type over $k$, and $f:X\to Y$ quasi-compact, quasi-separated and locally of finite type, with $X$ reduced. Then the normalization of $Y$ in $X$, $\nu:Y'\to Y$, is a finite morphism.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Lemma 54.15 (tag 03GR): the normalization of a Nagata scheme in a reduced scheme of finite type over it is finite, p. 140. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {K : Type} [Field K] [IsAlgClosed K]

theorem WeilConjectures.Etale.CurveCd.isFinite_fromNormalization (k : Type) [Field k] {Y : Scheme.{0}} (g : Y ⟶ Spec (.of k))
    [LocallyOfFiniteType g] {X : Scheme.{0}} (f : X ⟶ Y) [IsReduced X] [LocallyOfFiniteType f]
    [QuasiCompact f] [QuasiSeparated f] : IsFinite f.fromNormalization := by sorry
