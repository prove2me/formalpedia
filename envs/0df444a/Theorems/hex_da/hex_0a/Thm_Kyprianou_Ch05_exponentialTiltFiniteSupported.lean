-- Prove2me | Theorems.hex_da.hex_0a.Thm_Kyprianou_Ch05_exponentialTiltFiniteSupported
-- name    : Kyprianou.Ch05.exponentialTiltFiniteSupported
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T13:20:09.617415+00:00
-- url     : https://prove2.me/theorems/da0ac73e-daa4-50c6-9652-7906a63d33c1
-- title:
--   Exponential tilt is finite and supported
-- statement:
--   Exponential tilting at a finite Laplace rate yields a finite measure supported on the nonnegative ray.
-- source:
--   Kyprianou (2006), Chapter 5

import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Exp
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Set Kyprianou.Ch05
open scoped ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.exponentialTiltFiniteSupported (U : Measure Real) (s : Real) (hs : U (Iio 0) = 0)
    (hf : positiveLaplace U s < ⊤) :
    let V := U.withDensity (fun z : Real => ENNReal.ofReal (Real.exp (-s*z)))
    V univ < ⊤ ∧ V (Iio 0) = 0 := by sorry
