-- Prove2me | Theorems.hex_5f.hex_1f.Thm_Kyprianou_Ch05_exponentialTiltCumulativeBounds
-- name    : Kyprianou.Ch05.exponentialTiltCumulativeBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:12.193317+00:00
-- url     : https://prove2.me/theorems/5f1f2d23-3c73-5e79-b28a-268e03d13671
-- title:
--   Cumulative mass bounds for exponential tilting
-- statement:
--   Cumulative mass bounds for exponential tilting
-- source:
--   Kyprianou (2006), Theorems 5.13–5.15, Abelian implications.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.exponentialTiltCumulativeBounds
    (U : Measure Real) (s x : Real) (hs : 0 ≤ s) (hx : 0 ≤ x) :
    let V := U.withDensity (fun z : Real => ENNReal.ofReal (Real.exp (-s*z)))
    ENNReal.ofReal (Real.exp (-s*x))*U (Icc 0 x) ≤ V (Icc 0 x) ∧
      V (Icc 0 x) ≤ U (Icc 0 x) := by sorry
