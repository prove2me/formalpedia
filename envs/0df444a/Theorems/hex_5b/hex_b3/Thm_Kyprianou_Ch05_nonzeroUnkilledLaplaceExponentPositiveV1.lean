-- Prove2me | Theorems.hex_5b.hex_b3.Thm_Kyprianou_Ch05_nonzeroUnkilledLaplaceExponentPositiveV1
-- name    : Kyprianou.Ch05.nonzeroUnkilledLaplaceExponentPositiveV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T19:03:07.45693+00:00
-- url     : https://prove2.me/theorems/5bb3a4af-86fe-44a9-b9b9-69825d4d8bbc
-- title:
--   A nonzero unkilled exponent is strictly positive at every positive argument
-- statement:
--   A nonzero unkilled exponent is strictly positive at every positive argument
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.nonzeroUnkilledLaplaceExponentPositiveV1 (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) (h1 : 0 < Phi 1) :
    ∀ x, 0 < x → 0 < Phi x := by sorry
