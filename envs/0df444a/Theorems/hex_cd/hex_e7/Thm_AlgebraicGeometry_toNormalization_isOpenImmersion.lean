-- Prove2me | Theorems.hex_cd.hex_e7.Thm_AlgebraicGeometry_toNormalization_isOpenImmersion
-- name    : AlgebraicGeometry.toNormalization_isOpenImmersion
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:05:06.377579+00:00
-- url     : https://prove2.me/theorems/cde7cb62-31bb-5bdf-a650-1e1fa116858d
-- title:
--   A quasi-finite separated morphism is open in its normalization
-- statement:
--   Let $f:X\to Y$ be locally quasi-finite, locally of finite type, separated and quasi-compact. The canonical map from $X$ to the normalization of $Y$ in $X$ is an open immersion.
-- source:
--   Stacks Project, chapter Morphisms of Schemes (chapter PDF compiled 2026-07-14), Theorem 57.1 (tag 03GT), p. 150. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u

theorem AlgebraicGeometry.toNormalization_isOpenImmersion
    {X Y : Scheme.{u}} (f : X ⟶ Y) [LocallyQuasiFinite f]
    [LocallyOfFiniteType f] [IsSeparated f] [QuasiCompact f] :
    IsOpenImmersion f.toNormalization := by sorry
