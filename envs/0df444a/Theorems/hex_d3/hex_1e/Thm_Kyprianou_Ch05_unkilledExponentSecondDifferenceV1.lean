-- Prove2me | Theorems.hex_d3.hex_1e.Thm_Kyprianou_Ch05_unkilledExponentSecondDifferenceV1
-- name    : Kyprianou.Ch05.unkilledExponentSecondDifferenceV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:38:07.12697+00:00
-- url     : https://prove2.me/theorems/d31e4e0c-2826-58d4-8bd9-dcb21426ec20
-- title:
--   Second difference of an unkilled Laplace exponent as an integrated squared deficit
-- statement:
--   Second difference of an unkilled Laplace exponent as an integrated squared deficit
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.unkilledExponentSecondDifferenceV1 (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) (s : Real) (hs : 0 < s) :
    2 * Phi s - Phi (2*s) =
      ∫ v in Ioi (0 : Real), (1-Real.exp (-s*v))^2 ∂Pi := by sorry
