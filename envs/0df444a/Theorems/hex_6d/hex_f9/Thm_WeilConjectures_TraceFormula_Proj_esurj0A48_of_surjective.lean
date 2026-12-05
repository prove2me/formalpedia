-- Prove2me | Theorems.hex_6d.hex_f9.Thm_WeilConjectures_TraceFormula_Proj_esurj0A48_of_surjective
-- name    : WeilConjectures.TraceFormula.Proj.esurj0A48_of_surjective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T09:10:15.550525+00:00
-- url     : https://prove2.me/theorems/6df905c9-bf7a-555a-9151-c1cf4effe7df
-- title:
--   The surjectivity property passes to quotients
-- statement:
--   If $A\to B$ is a surjective local homomorphism of strictly henselian local rings and $A$ satisfies `ESurj0A48`, so does $B$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_f9.hex_aa.Def_WeilConjectures_P1Proper_ClosedFibreFiniteCovers

open WeilConjectures
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open WeilConjectures.P1Proper WeilConjectures.P1Proper.FFaith
universe u
variable {A B : Type u} [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
  (φ : A →+* B) (hφ : Function.Surjective φ)
include hφ

theorem WeilConjectures.TraceFormula.Proj.esurj0A48_of_surjective (h : ESurj0A48 A) : ESurj0A48 B := by sorry
