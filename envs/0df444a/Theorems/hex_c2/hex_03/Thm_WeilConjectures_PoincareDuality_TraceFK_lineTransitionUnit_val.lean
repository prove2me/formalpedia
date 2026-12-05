-- Prove2me | Theorems.hex_c2.hex_03.Thm_WeilConjectures_PoincareDuality_TraceFK_lineTransitionUnit_val
-- name    : WeilConjectures.PoincareDuality.TraceFK.lineTransitionUnit_val
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T14:38:40.388164+00:00
-- url     : https://prove2.me/theorems/c20399d5-999c-5b1a-b6cc-9cc960d4030b
-- title:
--   The transition unit is the coordinate
-- statement:
--   The transition unit on the overlap of the standard charts is the coordinate $X$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_e1.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineClass

open WeilConjectures WeilConjectures.PoincareDuality WeilConjectures.P1Coherent WeilConjectures.HigherDirectImage WeilConjectures.Etale
open WeilConjectures.PoincareDuality.TraceFK
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.P1Coherent
open WeilConjectures.P1Coherent.P1Open
open WeilConjectures.HigherDirectImage.Curve
open WeilConjectures.Etale.GabberAffine
variable (A : Type) [CommRing A]
set_option backward.isDefEq.respectTransparency.types false

theorem WeilConjectures.PoincareDuality.TraceFK.lineTransitionUnit_val :
    (lineTransitionUnit A).val =
      (mvInterToV (opU A) (opV A)).appTop ((opV A).topIso.inv (ψV A Polynomial.X)) := by sorry
