-- Prove2me | Theorems.hex_d1.hex_0c.Thm_Kyprianou_Ch05_monotoneDensityNormalisedBounds
-- name    : Kyprianou.Ch05.monotoneDensityNormalisedBounds
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T16:35:52.484015+00:00
-- url     : https://prove2.me/theorems/d10c0811-523f-5ee7-915b-0cb0e5bd34c2
-- title:
--   Secant bounds after positive common normalisation
-- statement:
--   Secant bounds after positive common normalisation
-- source:
--   Kyprianou (2006), Theorem 5.14.

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_68.hex_8e.Def_Kyprianou_Ch05_MonotoneDensity
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.monotoneDensityNormalisedBounds
    (U : Measure Real) (u L : Real → Real) (rho a x b : Real)
    (hx : 0 < x) (ha : 0 < a) (ha1 : a < 1) (hb : 1 < b)
    (hL : 0 < L x) (hr : 0 < rho)
    (hDensity : U = ((volume : Measure Real).restrict (Ici 0)).withDensity
      (fun z => ENNReal.ofReal (u z)))
    (hNonnegative : ∀ z : Real, 0 ≤ z → 0 ≤ u z)
    (hLocallyFinite : ∀ z : Real, U (Icc 0 z) < ⊤)
    (hm : MonotoneOn u (Icc (a*x) (b*x)) ∨ AntitoneOn u (Icc (a*x) (b*x))) :
    let F := fun z => (U (Icc 0 z)).toReal
    let C := x^rho*L x/Real.Gamma (1+rho)
    let A := (F x/C - F (a*x)/C)/(1-a)
    let B := (F (b*x)/C - F x/C)/(b-1)
    min A B ≤ u x*x/C ∧ u x*x/C ≤ max A B := by sorry
