-- Prove2me | Theorems.hex_b0.hex_e6.Thm_Kyprianou_Ch05_densityIntegralScaleRatio
-- name    : Kyprianou.Ch05.densityIntegralScaleRatio
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T20:27:14.510536+00:00
-- url     : https://prove2.me/theorems/b0e69285-f445-477f-a17a-e2145b3b411f
-- title:
--   Normalise a density integral by rescaling to the unit interval
-- statement:
--   Normalise a density integral by rescaling to the unit interval
-- source:
--   Kyprianou (2006), Theorems 5.13–5.15, Abelian implications.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch05
set_option autoImplicit false

theorem Kyprianou.Ch05.densityIntegralScaleRatio
    (u : Real → Real) (x : Real) (hx : 0 < x) (hu : 0 < u x) :
    (∫ t in Ioc (0 : Real) x, u t)/(x*u x) =
      ∫ y in Ioc (0 : Real) 1, u (x*y)/u x := by sorry
