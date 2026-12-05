-- Prove2me | Theorems.hex_68.hex_8f.Thm_AlgebraicGeometry_Scheme_Modules_structureSheaf_isInvertible
-- name    : AlgebraicGeometry.Scheme.Modules.structureSheaf_isInvertible
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T21:03:30.195074+00:00
-- url     : https://prove2.me/theorems/688f665e-5041-522d-a336-02d06a8b60d9
-- title:
--   The structure sheaf is an invertible module
-- statement:
--   For every scheme $X$, $\mathcal O_X$ viewed as an $\mathcal O_X$-module is invertible (Lean `Scheme.Modules.IsInvertible`).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a9.hex_f3.Def_AlgebraicGeometry_RelativePicardFunctor

set_option autoImplicit false
universe u
open CategoryTheory AlgebraicGeometry

theorem AlgebraicGeometry.Scheme.Modules.structureSheaf_isInvertible (X : Scheme.{u}) :
    Scheme.Modules.IsInvertible (SheafOfModules.unit X.ringCatSheaf) := by sorry
