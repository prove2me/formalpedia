-- Prove2me | Theorems.hex_6a.hex_c7.Thm_WeilConjectures_TraceFormula_Finiteness_isAffine_QB
-- name    : WeilConjectures.TraceFormula.Finiteness.isAffine_QB
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T21:25:12.339089+00:00
-- url     : https://prove2.me/theorems/6ac7ed44-bd6b-4f26-9268-7f20f2c1f85d
-- title:
--   The cover is affine over a principal chart
-- statement:
--   If $p$ is finite and the complement of $D_0$ in the chart `cB` is $D(g)$, then `QB` is affine.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_0c.hex_bb.Def_WeilConjectures_TraceFormula_FinitenessRadGenChart

open WeilConjectures WeilConjectures.TraceFormula
open WeilConjectures.TraceFormula.Finiteness
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct
open WeilConjectures.Etale WeilConjectures.ProjLine
set_option backward.isDefEq.respectTransparency.types false
attribute [local instance] ULift.algebra'
variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) (i j : Fin 2) (hij : i ≠ j)
  (B : Type) [CommRing B] [Algebra A B]

theorem WeilConjectures.TraceFormula.Finiteness.isAffine_QB [IsFinite p] (g : B[X])
    (hg : (cB i j hij B) ⁻¹' Set.range (jB i0 B) = {x | g ∉ x.asIdeal}) :
    IsAffine (QB i0 p i j hij B) := by sorry
