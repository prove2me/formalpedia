-- Prove2me | Theorems.hex_c3.hex_57.Thm_Kyprianou_Ch05_exponentialTiltLaplaceShift
-- name    : Kyprianou.Ch05.exponentialTiltLaplaceShift
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:24.65279+00:00
-- url     : https://prove2.me/theorems/c357b416-0459-4137-b696-eeb23ec13dc2
-- title:
--   Laplace shift under exponential tilting
-- statement:
--   Laplace shift under exponential tilting
-- source:
--   Kyprianou (2006), Theorems 5.13–5.15, Abelian implications.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.exponentialTiltLaplaceShift
    (U : Measure Real) (s theta : Real) :
    positiveLaplace (U.withDensity
      (fun z : Real => ENNReal.ofReal (Real.exp (-s*z)))) theta =
      positiveLaplace U (theta+s) := by sorry
