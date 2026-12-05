-- Prove2me | Theorems.hex_83.hex_b9.Thm_WeilConjectures_TraceFormula_Additivity_isZero_of_geomPt_fibers
-- name    : WeilConjectures.TraceFormula.Additivity.isZero_of_geomPt_fibers
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:38:17.854148+00:00
-- url     : https://prove2.me/theorems/83b9bf11-1ce1-4b51-a397-90b384f44c0a
-- title:
--   An étale sheaf whose fibers at all geometric points over points vanish is zero
-- statement:
--   Let $T$ be a scheme and $H$ an abelian sheaf on $T_{\mathrm{et}}$. If for every point $t\in T$ the fiber of $H$ at the geometric point over $t$ (`geomPt`) is zero, then $H$ is zero.
-- source:
--   Auxiliary lemma of this formalization (standard étale cohomology, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_e5.Def_FiniteFields_Etale_Cohomology
import Definitions.hex_1b.hex_7c.Def_FiniteFields_Etale_Sites
import Definitions.hex_b7.hex_e8.Def_WeilConjectures_Etale_OpenClosedPoints

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian
open WeilConjectures.Etale
set_option backward.isDefEq.respectTransparency.types false
open ZeroObject

theorem WeilConjectures.TraceFormula.Additivity.isZero_of_geomPt_fibers {T : Scheme.{0}} (H : SmallEtaleAbelianSheaf T)
    (h : ∀ t : T, IsZero ((Scheme.pointSmallEtale (geomPt T t)).sheafFiber (A := Ab.{1}).obj H)) :
    IsZero H := by sorry
